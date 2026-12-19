// The PhyloSpec navigator: reads data/navigator.json (scripts/render-site.py).
(() => {
  const $ = s => document.querySelector(s);
  const esc = s => String(s ?? '').replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
  const short = n => n.replace(/^PhyloLean\.Spec\./, '').replace(/^PhyloLean\./, '');

  // Issue references outside code: "CODEPhylo/phylospec#207", "phylospec#205", bare "#15" (this repo).
  function links(s) {
    return s
      .replace(/\b(?:CODEPhylo\/)?(phylospec|phylolean)#(\d+)/g,
        (_, r, n) => `<a href="https://github.com/CODEPhylo/${r}/issues/${n}">${r}#${n}</a>`)
      .replace(/(^|[\s(])#(\d+)\b/g, (_, p, n) => `${p}<a href="https://github.com/CODEPhylo/phylolean/issues/${n}">#${n}</a>`);
  }
  // Inline markdown: `code`, **bold**, *italic*, issue links (not inside code).
  function inline(s) {
    return esc(s).split(/(`[^`]*`)/).map(seg => seg.startsWith('`') && seg.endsWith('`') && seg.length > 1
      ? `<code>${seg.slice(1, -1)}</code>`
      : links(seg.replace(/(^|[^*])\*([^*\s][^*]*)\*(?!\*)/g, '$1<i>$2</i>'))
    ).join('').replace(/\*\*([\s\S]+?)\*\*/g, '<b>$1</b>');
  }
  // Docstrings: paragraphs, pipe tables, indented display lines.
  function md(text) {
    if (!text) return '';
    const out = [];
    for (const block of text.trim().split(/\n\s*\n/)) {
      const lines = block.split('\n');
      if (lines.every(l => l.trim().startsWith('|'))) {
        const cells = l => l.trim().replace(/^\||\|$/g, '').split('|').map(c => c.trim());
        const body = lines.filter(l => !/^\s*\|[-:| ]+\|\s*$/.test(l));
        out.push('<table>' + body.map((l, i) => '<tr>' + cells(l).map(c =>
          i === 0 ? `<th>${inline(c)}</th>` : `<td>${inline(c)}</td>`).join('') + '</tr>').join('') + '</table>');
      } else if (lines.every(l => /^ {2,}/.test(l))) {
        out.push(`<p style="text-align:center">${inline(block.trim())}</p>`);
      } else {
        out.push(`<p>${inline(lines.join(' '))}</p>`);
      }
    }
    return out.join('');
  }

  // LaTeX, with KaTeX (navigator.html); the source as code if KaTeX is missing or rejects it.
  function tex(src, display) {
    if (window.katex) {
      try { return katex.renderToString(src, { displayMode: display, throwOnError: true }); }
      catch (e) { console.error('KaTeX:', e.message, src); }
    }
    return `<code class="tex">${esc(src)}</code>`;
  }
  // Prose with $inline math$ and `code`; code is linked to its source when the exporter located
  // the Lean name it starts with (`names`).
  function prose(s, names) {
    return String(s ?? '').split(/(\$[^$]+\$|`[^`]*`)/).map(seg => {
      if (seg.length > 2 && seg.startsWith('$') && seg.endsWith('$')) return tex(seg.slice(1, -1), false);
      if (seg.length > 1 && seg.startsWith('`') && seg.endsWith('`')) {
        const c = seg.slice(1, -1), head = (c.match(/^[^\s(),:]+/) || [''])[0], url = names && names[head];
        return url ? `<a href="${esc(url)}"><code>${esc(c)}</code></a>` : `<code>${esc(c)}</code>`;
      }
      return links(esc(seg));
    }).join('');
  }

  function lawSection(l) {
    const w = l.law;
    if (!w) return '';
    const thm = w.source ? `<a href="${esc(w.source)}"><code>${esc(short(w.theorem))}</code></a>` : `<code>${esc(short(w.theorem))}</code>`;
    const via = w.mentions && w.mentions !== l.lean
      ? ` It is stated for <code>${esc(short(w.mentions))}</code>, which <code>${esc(short(l.lean))}</code> unfolds to by definition.` : '';
    // The formulas: each is printed by the exporter from the statement of a proved theorem
    // (PhyloLean/Spec/Latex.lean). Nothing here is written by hand.
    const ds = w.display || [];
    const dthm = d => d.source ? `<a href="${esc(d.source)}"><code>${esc(short(d.theorem))}</code></a>`
      : `<code>${esc(short(d.theorem))}</code>`;
    // The symbols a measure line may use; their definitions are in PhyloLean/Spec/Latex.lean.
    const legend = [
      ['\\mathcal{R}_{n}', '\\mathcal{R}_n', 'the ranked trees on the n taxa'],
      ['\\mathcal{T}_{', '\\mathcal{T}_r(y_0, \\dots, y_{n-3}, R)', 'the time-tree with ranked tree r, tips at the present and those node heights, the root at R'],
      ['\\Phi_{', '\\Phi_{A,\\tau}(z)', 'the sampling ages and the sampled-ancestor tree with ancestors A and ranked tree τ, at the coordinates z = (x, y)'],
      ['\\mathrm{fits}', '\\mathrm{fits}(\\tau, A)', 'τ carries the ancestors A below its root'],
      ['\\mathrm{pr}_{2}', '\\mathrm{pr}_2', 'the tree, forgetting the sampling ages'],
      ['\\mathrm{Leb}', '\\mathrm{Leb}', 'Lebesgue measure'],
      ['_{*}', 'f_*', 'the image of a measure under f'],
      ['\\mathrm{sort}', '\\mathrm{sort}(E)_i', 'the i-th smallest element of E, counted from 0'],
      ['\\mathrm{d}\\nu', '\\nu', 'the reference measure on the time-trees whose tips are sampled at the given ages (the sum over ranked trees of Lebesgue measure on the valid heights); inside the integral, x_j, τ_i, k_i and m are those of the tree t'],
    ];
    const legendFor = m => {
      const xs = legend.filter(([k]) => m.includes(k)).map(([, sym, v]) => `${tex(sym, false)}: ${esc(v)}`);
      return xs.length ? ` Symbols: ${xs.join('; ')}.` : '';
    };
    const caption = d => ({
      density: 'The density p, generated',
      measure: 'A reference measure, generated',
      set: 'The domain, generated',
    }[d.kind] || 'Generated');
    const formulas = ds.length
      ? ds.map(d => `<div class="formula">${tex(d.latex, true)}</div>
          ${d.measure ? `<div class="formula">${tex(d.measure, true)}</div>` : ''}
          <p class="caveat">${caption(d)}${d.measure ? ', with the law around it (the sums, images and restrictions of the statement)' : ''}
          from the statement of the theorem ${dthm(d)}, not written by hand.${legendFor(d.measure || d.latex)}</p>
          <details class="type"><summary>The statement of <code>${esc(short(d.theorem))}</code></summary><pre>${esc(d.statement)}</pre></details>`).join('')
      : `<p class="caveat">No formula is shown: ${esc(w.displayPending || 'no display theorem')}. Formulas here are only
          generated from proved statements (<a href="https://github.com/CODEPhylo/phylolean/issues/19">#19</a>);
          the law is the statement of the theorem below.</p>`;
    return `<div class="label">Law</div>
      <div class="law">
        ${formulas}
        <p>${prose(w.where, w.names)}</p>
        <dl>
          <dt>Reference measure</dt><dd>${prose(w.reference, w.names)}</dd>
          <dt>Normaliser</dt><dd>${prose(w.normaliser, w.names)}</dd>
          <dt>Theorem</dt><dd>${thm}.${via}</dd>
        </dl>
        <details class="type" open><summary>The statement of <code>${esc(short(w.theorem))}</code></summary><pre>${esc(w.statement)}</pre></details>
      </div>`;
  }

  function examplesSection(l) {
    const xs = l.examples || [];
    if (!xs.length) return '';
    const rows = xs.map(x => {
      const args = Object.entries(x.arguments).map(([k, v]) =>
        `<span class="arg"><b>${esc(k)}</b> = <code>${esc(String(v))}</code></span>`).join('');
      const thm = x.theoremSource ? `<a href="${esc(x.theoremSource)}"><code>${esc(short(x.theorem))}</code></a>`
        : `<code>${esc(short(x.theorem))}</code>`;
      return `<tr><td><code class="newick">${esc(x.newick)}</code></td><td>${args}</td>
        <td class="ld">${esc(String(x.logDensity))}</td><td>${thm}</td></tr>`;
    }).join('');
    return `<div class="label">Worked examples</div>
      <table class="examples"><tr><th>Tree</th><th>Arguments</th><th>Log-density</th><th>Exact by</th></tr>${rows}</table>
      <p class="caveat">From <code>lake exe phylospec-ref</code>, in floating point. Over the reals the program is
      proved equal to the log of the density above, on the reference measure above, by the theorem named; the
      Newick reader and rounding are not verified.</p>`;
  }

  let data, rows, filter = 'all', query = '';
  const key = r => {
    const k = `${r.namespace}.${r.name}(${r.arguments.map(a => a.name).join(',')})`;
    // overloads with the same argument names (Coalescent's PositiveReal and PopulationFunction ones) differ in types
    return rows.filter(x => `${x.namespace}.${x.name}(${x.arguments.map(a => a.name).join(',')})` === k).length > 1
      ? `${r.namespace}.${r.name}(${r.arguments.map(a => a.name + ':' + a.type).join(',')})` : k;
  };
  const failing = r => r.lean.some(l => l.failures.length);
  const kind = r => r.status === 'mapped' ? 'mapped' : 'unformalised';

  function haystack(r) {
    return [r.namespace, r.name, r.description, r.reason, ...r.arguments.map(a => a.name + ' ' + a.type),
      ...r.lean.map(l => l.lean + ' ' + (l.doc || ''))].join(' ').toLowerCase();
  }
  function visible(r) {
    if (filter === 'mapped' && r.status !== 'mapped') return false;
    if (filter === 'unformalised' && r.status === 'mapped') return false;
    if (filter === 'failing' && !failing(r)) return false;
    return !query || query.split(/\s+/).every(w => r._h.includes(w));
  }

  function renderList() {
    const groups = {};
    rows.filter(visible).forEach(r => {
      const g = r.nested ? 'Generators of nested arguments' : r.namespace.replace(/^phylospec\./, '');
      (groups[g] ||= []).push(r);
    });
    const cur = decodeURIComponent(location.hash.slice(1));
    const html = Object.entries(groups).map(([g, rs]) => `<h3>${esc(g)}</h3>` + rs.map(r => {
      const k = key(r);
      return `<a href="#${encodeURIComponent(k)}" ${k === cur ? 'aria-current="true"' : ''}>
        <i class="dot ${kind(r)}" title="${r.status === 'mapped' ? 'Formalised' : 'Not formalised yet'}"></i>
        <span class="nm">${esc(r.name)}</span><span class="args">(${esc(r.arguments.map(a => a.name).join(', '))})</span>
        ${failing(r) ? '<span class="flag">failure</span>' : ''}</a>`;
    }).join('')).join('');
    $('#list').innerHTML = html || '<p class="none">Nothing matches.</p>';
  }

  function leanArgType(l, name) {
    const i = l.arguments.indexOf(name);
    if (i < 0) return l.data.includes(name) ? '<span class="opt">data (fixed, not random)</span>'
      : (l.omitted.includes(name) ? '<span class="opt">left out (see the law)</span>' : '<span class="opt">—</span>');
    const t = l.argumentTypes[i];
    if (t && typeof t === 'object') {
      const inner = t.arguments.map((a, j) => {
        const u = t.argumentTypes[j];
        return `${esc(a)} : <code>${esc(typeof u === 'object' ? u.component : short(String(u)))}</code>`;
      }).join('<br>');
      return `<code>${esc(t.component.split('.').pop())}</code><span class="sub">${inner}</span>`;
    }
    return `<code>${esc(short(String(t)))}</code>`;
  }

  function argTable(r, l) {
    const head = `<tr><th>Argument</th><th>PhyloSpec</th>${l ? '<th>Lean</th>' : ''}<th>Description</th></tr>`;
    return `<table class="args">${head}${r.arguments.map(a => `<tr>
      <td class="n">${esc(a.name)}</td>
      <td><code>${esc(a.type)}</code>${a.required === false ? `<span class="sub">optional${'default' in a ? `, default ${esc(JSON.stringify(a.default))}` : ''}</span>` : ''}</td>
      ${l ? `<td>${leanArgType(l, a.name)}</td>` : ''}
      <td>${inline(a.description || '')}</td></tr>`).join('')}</table>`;
  }

  function msgs(list, cls, label) {
    return list.map(s => `<div class="msg ${cls}"><b>${label}</b>${inline(s.replace(/^(\w+ )?PhyloLean\.\S+: /, (m, w) => w ? w.trim() + ': ' : ''))}</div>`).join('');
  }

  function renderDetail() {
    const k = decodeURIComponent(location.hash.slice(1));
    const r = rows.find(x => key(x) === k);
    if (!r) {
      $('#detail').innerHTML = `<p class="empty">Choose a component on the left.</p>`;
      return;
    }
    const status = r.status === 'mapped'
      ? `<span class="pill mapped">Formalised</span>${failing(r) ? '<span class="pill failing">Domain failures</span>' : ''}`
      : '<span class="pill unformalised">Not formalised yet</span>';
    let html = `<p class="sig">${esc(r.name)}(${esc(r.arguments.map(a => a.name).join(', '))})</p>
      <p class="ns">${esc(r.namespace)} · generates <code>${esc(r.generatedType)}</code></p>
      <p>${status}</p><p class="desc">${inline(r.description)}</p>`;
    for (const u of (r.status === 'mapped' ? r.unformalisedForms || [] : [])) {
      html += `<div class="msg reason"><b>Not formalised:</b> ${inline(u.reason)}</div>`;
    }
    if (r.status !== 'mapped') {
      html += r.reason ? `<div class="msg reason">${inline(r.reason)}</div>` : '';
      html += `<div class="label">Arguments</div>${argTable(r, null)}`;
    }
    for (const l of r.lean) {
      html += `<div class="card">
        <h2>${l.source ? `<a href="${esc(l.source)}">${esc(short(l.lean))}</a>` : esc(short(l.lean))}</h2>
        <span class="pill proved">${esc(l.status)}</span>${l.note ? `<span class="opt">${inline(l.note)}</span>` : ''}
        <div class="doc">${md(l.doc)}</div>
        ${lawSection(l)}
        ${examplesSection(l)}
        <div class="label">Arguments</div>${argTable(r, l)}
        ${l.constraint ? `<div class="label">Constraint across the arguments</div><code>${esc(l.constraint)}</code>` : ''}
        ${l.failures.length || l.findings.length ? `<div class="label">Domain comparison</div>` : ''}
        ${msgs(l.failures, 'fail', 'Failure')}${msgs(l.findings.filter(f => !f.startsWith('ACCEPTED ')), 'find', 'Finding')}${msgs(l.findings.filter(f => f.startsWith('ACCEPTED ')).map(f => f.replace(/^ACCEPTED (PhyloLean\.\S+: )/, '$1')), 'find', 'Accepted narrowing')}
        <details class="type"><summary>Full Lean type</summary><pre>${esc(l.leanType)}</pre></details>
      </div>`;
    }
    $('#detail').innerHTML = html;
    document.querySelectorAll('#list a').forEach(a => a.toggleAttribute('aria-current', decodeURIComponent(a.hash.slice(1)) === k));
  }

  function counts() {
    const n = { all: rows.length, mapped: 0, unformalised: 0, failing: 0 };
    rows.forEach(r => { n[r.status === 'mapped' ? 'mapped' : 'unformalised']++; if (failing(r)) n.failing++; });
    document.querySelectorAll('.filters button').forEach(b => b.querySelector('span').textContent = n[b.dataset.f]);
  }

  fetch('data/navigator.json').then(r => r.json()).then(d => {
    data = d;
    rows = d.rows.map(r => Object.assign(r, { _h: haystack(r) }));
    const s = d.site;
    const nested = rows.filter(r => r.nested), nm = nested.filter(r => r.status === 'mapped').length;
    $('#meta').innerHTML = `${s.mappedOverloads} of ${s.distributionOverloads} distribution overloads formalised`
      + (nested.length ? `, and ${nm} of ${nested.length} generators of nested arguments (population functions, Q-matrices and base distributions)` : '')
      + (s.phylospecVersion ? `, against PhyloSpec's core library ${esc(s.phylospecVersion)}` : '')
      + (s.commit ? `; built from <a href="https://github.com/CODEPhylo/phylolean/commit/${s.commit}">${s.commit.slice(0, 7)}</a>.` : '.');
    counts();
    if (!location.hash) {
      const first = rows.find(r => r.status === 'mapped');
      if (first) history.replaceState(null, '', '#' + encodeURIComponent(key(first)));
    }
    renderList();
    renderDetail();
  }).catch(e => { $('#detail').innerHTML = `<p class="empty">Could not load the data: ${esc(e)}</p>`; });

  addEventListener('hashchange', renderDetail);
  $('#q').addEventListener('input', e => { query = e.target.value.trim().toLowerCase(); renderList(); });
  document.querySelectorAll('.filters button').forEach(b => b.addEventListener('click', () => {
    filter = b.dataset.f;
    document.querySelectorAll('.filters button').forEach(x => x.setAttribute('aria-pressed', x === b));
    renderList();
  }));
})();
