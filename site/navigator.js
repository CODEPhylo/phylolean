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
      ['\\Phi_{', '\\Phi_{A,\\tau}(y)', 'the sampled-ancestor tree with ancestors A and ranked tree τ, at the heights y'],
      ['\\mathrm{fits}', '\\mathrm{fits}(\\tau, A)', 'τ carries the ancestors A below its root'],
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
    // The density comes first; the definitions of its symbols follow, folded away when there are
    // many; the law around a density (the sums, images and restrictions of the statement) is folded.
    const one = d => `<div class="formula" tabindex="0">${tex(d.latex, true)}</div>
          <p class="caveat">${caption(d)} from the statement of the theorem ${dthm(d)}, not written by hand.${d.measure ? '' : legendFor(d.latex)}</p>
          ${d.measure ? `<details class="type"><summary>The measure it is the density of</summary>
            <div class="formula" tabindex="0">${tex(d.measure, true)}</div>
            <p class="caveat">The sums, images and restrictions of the same statement, with the density as p.${legendFor(d.measure)}</p></details>` : ''}
          <details class="type"><summary>The statement of <code>${esc(short(d.theorem))}</code></summary><pre>${esc(d.statement)}</pre></details>`;
    const main = ds.find(d => d.kind === 'density') || ds.find(d => /_density$/.test(d.theorem)) || ds[0];
    const rest = ds.filter(d => d !== main);
    const formulas = ds.length
      ? one(main) + (rest.length ? `<details class="defs" ${rest.length <= 2 ? 'open' : ''}>
          <summary>The symbols of the formula: ${rest.length} definition${rest.length > 1 ? 's' : ''}, each generated from a proved statement</summary>
          ${rest.map(one).join('')}</details>` : '')
      : `<p class="caveat">No formula is shown: ${esc(w.displayPending || 'no display theorem')}. Formulas here are only
          generated from proved statements (<a href="https://github.com/CODEPhylo/phylolean/issues/19">#19</a>);
          the law is the statement of the theorem below.</p>`;
    const O = 'https://github.com/CODEPhylo/phylolean/blob/main/PhyloLean/Spec/Oriented.lean';
    const L = 'https://github.com/CODEPhylo/phylolean/blob/main/PhyloLean/BirthDeath/Forward/OrientedSALaws.lean';
    const sp = { 'PSDistribution.oriented_dens': O, 'map_forget_oriented_law': O, 'Spec/Oriented.lean': O,
      'Forward/OrientedSALaws.lean': L, 'orientLaw_rootIidPrior': O, 'map_forget_orientLaw_rootIidPrior': O, 'orientLaw_withDensity': L,
      'orientLaw_fbdAgesLaw': L, 'map_forget_orientLaw_saRootPrior': L };
    const space = {
      density: 'Tree priors are stated on **labelled unoriented trees**, a labelled tree counted once however its nodes are drawn, and the **reference log-density** is the log of the density there: the log of the formula above. On labelled oriented trees, each node with a left and a right child, where a model that tells the two children apart lives, the same law with its orientation uniform has the formula divided by $2^{n-1}$, its log less $(n-1)\\log 2$: each of the $2^{n-1}$ orientations of a tree has the same share (`PSDistribution.oriented_dens`), and forgetting the orientation gives this law back (`map_forget_oriented_law`).',
      ancestors: 'The formula above is the density on labelled unoriented sampled-ancestor trees, and its log is the **reference log-density**. On labelled oriented trees, a sampled ancestor written as a zero-length leaf beside its descendant, a law with the density $f$ has the density $f/2^{n-1}$ when its orientation is uniform (`orientLaw_withDensity`); it is proved for the law with the origin integrated out (`orientLaw_fbdAgesLaw`), and given the root age the law oriented uniformly gives this law back when the orientation is forgotten (`map_forget_orientLaw_saRootPrior`), both in `Forward/OrientedSALaws.lean`. This binding has no oriented form of its own yet.',
      rootAge: 'Tree priors are stated on **labelled unoriented trees**. The formula above is the density of the heights below the root on each labelled unoriented ranked tree, and its log is the **reference log-density**. This binding fixes the root height, so it is a kernel and not a density on tree space; oriented uniformly it is, on each oriented ranked tree, the same density divided by $2^{n-1}$ (`orientLaw_rootIidPrior`), and forgetting the orientation gives this law back (`map_forget_orientLaw_rootIidPrior`).',
    }[l.treeSpace];
    const bold = s => s.replace(/\*\*([^*]+)\*\*/g, '<b>$1</b>');
    return `<div class="label">Law</div>
      <div class="law">
        ${formulas}
        <p>${prose(w.where, w.names)}</p>
        <dl>
          <dt>Reference measure</dt><dd>${prose(w.reference, w.names)}</dd>
          <dt>Normaliser</dt><dd>${prose(w.normaliser, w.names)}</dd>
          ${space ? `<dt>Tree space</dt><dd>${bold(prose(space, sp))}</dd>` : ''}
          <dt>Theorem</dt><dd>${thm}.${via}</dd>
        </dl>
        <details class="type" open><summary>The statement of <code>${esc(short(w.theorem))}</code></summary><pre>${esc(w.statement)}</pre></details>
      </div>`;
  }

  function examplesSection(l) {
    const xs = l.examples || [];
    if (!xs.length) return '';
    const any = xs.some(x => x.logDensityOriented != null);
    const rows = xs.map(x => {
      const args = Object.entries(x.arguments).map(([k, v]) =>
        `<span class="arg"><b>${esc(k)}</b> = <code>${esc(String(v))}</code></span>`).join('');
      const named = x.theoremSource ? `<a href="${esc(x.theoremSource)}"><code>${esc(short(x.theorem))}</code></a>`
        : `<code>${esc(short(x.theorem))}</code>`;
      const thm = x.theorem ? named : '';
      const tree = x.newick ? `<code class="newick">${esc(x.newick)}</code>` : `<code>${esc(x.tree)}</code>, ${x.taxa} taxa`;
      return `<tr><td>${tree}</td><td>${args}</td>
        <td class="ld">${esc(String(x.logDensity))}</td>
        ${any ? `<td class="ld">${x.logDensityOriented == null ? '—' : esc(String(x.logDensityOriented))}</td>` : ''}<td>${thm}</td></tr>`;
    }).join('');
    return `<div class="label">Worked examples</div>
      <table class="examples"><tr><th>Tree</th><th>Arguments</th>${any
        ? '<th>Reference log-density (unoriented trees)</th><th>Log-density on oriented trees</th>' : '<th>Log-density</th>'}<th>Exact by</th></tr>${rows}</table>
      <p class="caveat">${any ? `The first number is the <b>reference</b>: the log-density on labelled unoriented trees, the log of the
      formula above. The second is the log-density of the same law on labelled oriented trees, its orientation uniform: the reference
      less (n − 1) log 2. ` : ''}From <code>lake exe phylospec-ref</code>, in floating point. Where a theorem is named, over the reals the program is
      proved equal to the log of the density above, on the reference measure above, by that theorem; the
      Newick reader and rounding are not verified. A tree given by its name is in the data file, with its
      Newick string and sampling ages. All the reference values, to test an engine against:
      <a href="data/reference-densities.json" download>reference-densities.json</a>.</p>`;
  }

  let data, rows, filter = 'all', query = '';
  const key = r => {
    const k = `${r.namespace}.${r.name}(${r.arguments.map(a => a.name).join(',')})`;
    // overloads with the same argument names (Coalescent's PositiveReal and PopulationFunction ones) differ in types
    return rows.filter(x => `${x.namespace}.${x.name}(${x.arguments.map(a => a.name).join(',')})` === k).length > 1
      ? `${r.namespace}.${r.name}(${r.arguments.map(a => a.name + ':' + a.type).join(',')})` : k;
  };
  const twins = r => rows.filter(x => x.namespace === r.namespace && x.name === r.name
    && x.arguments.map(a => a.name).join() === r.arguments.map(a => a.name).join());
  // the argument list, with the type of each argument whose type differs between such overloads
  const argList = r => {
    const ts = twins(r);
    return r.arguments.map((a, i) => ts.some(x => x.arguments[i].type !== a.type) ? `${a.name}: ${a.type}` : a.name).join(', ');
  };
  const failing = r => r.lean.some(l => l.failures.length);
  const narrowed = r => r.lean.some(l => l.findings.some(f => f.startsWith('ACCEPTED ')));
  const kind = r => r.status === 'mapped' ? 'mapped' : 'unformalised';

  function haystack(r) {
    return [r.namespace, r.name, r.description, r.reason, ...r.arguments.map(a => a.name + ' ' + a.type),
      ...r.lean.map(l => l.lean + ' ' + (l.doc || ''))].join(' ').toLowerCase();
  }
  function visible(r) {
    if (filter === 'mapped' && r.status !== 'mapped') return false;
    if (filter === 'unformalised' && r.status === 'mapped') return false;
    if (filter === 'failing' && !failing(r)) return false;
    if (filter === 'narrowed' && !narrowed(r)) return false;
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
        <span class="nm">${esc(r.name)}</span><span class="args" title="${esc(argList(r))}">(${esc(argList(r))})</span>
        ${failing(r) ? '<span class="flag">failure</span>' : ''}</a>`;
    }).join('')).join('');
    $('#list').innerHTML = html || '<p class="none">Nothing matches.</p>';
    showCurrent();
  }
  // keep the chosen overload in view in the list, without moving the page
  function showCurrent() {
    const list = $('#list'), a = list.querySelector('a[aria-current]');
    if (!a) return;
    const top = a.getBoundingClientRect().top - list.getBoundingClientRect().top + list.scrollTop, head = 32;
    if (top < list.scrollTop + head) list.scrollTop = top - head;
    else if (top + a.offsetHeight > list.scrollTop + list.clientHeight) list.scrollTop = top + a.offsetHeight - list.clientHeight;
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

  // The checker's kinds of finding, in plain words.
  const kinds = {
    WIDER: 'Wider than PhyloSpec',
    ABSENT: 'Not compared',
    UNCHECKED: 'Not checked',
    NARROWER: 'Failure',
    ACCEPTED: 'Narrower, by design',
  };
  function msgs(list, cls, label) {
    return list.map(s => {
      const m = s.match(/^(\w+) PhyloLean\.\S+: /);
      return `<div class="msg ${cls}"><b>${(m && kinds[m[1]]) || label}</b>${inline(m ? s.slice(m[0].length) : s)}</div>`;
    }).join('');
  }
  const plainNote = s => s
    .replace(/(\d+) accepted narrowings?/g, (_, n) => `${n} argument domain${n > 1 ? 's' : ''} narrower than PhyloSpec's, by design`)
    .replace(/(\d+) WIDER/g, (_, n) => `${n} argument domain${n > 1 ? 's' : ''} wider than PhyloSpec's`)
    .replace(/(\d+) NARROWER/g, (_, n) => `${n} domain failure${n > 1 ? 's' : ''}`)
    .replace(/(\d+) UNCHECKED/g, (_, n) => `${n} constraint${n > 1 ? 's' : ''} not checked`)
    .replace(/(\d+) ABSENT/g, (_, n) => `${n} constraint${n > 1 ? 's' : ''} not compared`);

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
    let html = `<p class="sig">${esc(r.name)}(${esc(argList(r))})</p>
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
        <span class="pill proved">${esc(l.status)}</span>${l.note ? `<span class="opt">${inline(plainNote(l.note))}</span>` : ''}
        <div class="doc">${md(l.doc)}</div>
        ${(l.sources || []).length ? `<div class="label">Literature</div><ul class="lit">${l.sources.map(s =>
          `<li><a href="references.html#${esc(s.key)}">${esc(s.label)}</a>. ${esc(s.reference.replace(/^.*?\(\d{4}\)\. /, ''))}${
            s.doi ? ` <a href="https://doi.org/${esc(s.doi)}">doi:${esc(s.doi)}</a>` : ''}</li>`).join('')}</ul>` : ''}
        ${lawSection(l)}
        ${examplesSection(l)}
        <div class="label">Arguments</div>${argTable(r, l)}
        ${l.constraint ? `<div class="label">Constraint across the arguments</div><code>${esc(l.constraint)}</code>` : ''}
        ${l.failures.length || l.findings.length ? `<div class="label">Domain comparison</div>
          <p class="caveat">PhyloSpec's argument types and constraints against the Lean ones, by testing points on
          their boundaries, not by proof. <b>Failure</b>: a value PhyloSpec allows has no meaning here.
          <b>Narrower, by design</b>: such a value at which no law exists, with the reason. <b>Wider</b>: the law
          exists at values PhyloSpec excludes. <b>Not compared</b>, <b>Not checked</b>: a PhyloSpec constraint the
          test does not reach.</p>` : ''}
        ${msgs(l.failures, 'fail', 'Failure')}${msgs(l.findings.filter(f => f.startsWith('ACCEPTED ')), 'find', 'Narrower, by design')}${msgs(l.findings.filter(f => !f.startsWith('ACCEPTED ')), 'find', 'Finding')}
        <details class="type"><summary>Full Lean type</summary><pre>${esc(l.leanType)}</pre></details>
      </div>`;
    }
    $('#detail').innerHTML = html;
    document.querySelectorAll('#list a').forEach(a => a.toggleAttribute('aria-current', decodeURIComponent(a.hash.slice(1)) === k));
    showCurrent();
  }

  function counts() {
    const n = { all: rows.length, mapped: 0, unformalised: 0, failing: 0, narrowed: 0 };
    rows.forEach(r => { n[r.status === 'mapped' ? 'mapped' : 'unformalised']++; if (failing(r)) n.failing++; if (narrowed(r)) n.narrowed++; });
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

  addEventListener('hashchange', () => {
    renderDetail();
    // a new overload starts at its top
    const d = $('#detail');
    if (d.getBoundingClientRect().top < 0) d.scrollIntoView();
  });
  $('#q').addEventListener('input', e => { query = e.target.value.trim().toLowerCase(); renderList(); });
  document.querySelectorAll('.filters button').forEach(b => b.addEventListener('click', () => {
    filter = b.dataset.f;
    document.querySelectorAll('.filters button').forEach(x => x.setAttribute('aria-pressed', x === b));
    renderList();
  }));
})();
