// Typeset the mathematics of a prose page with KaTeX: elements of class "math" hold TeX.
addEventListener('DOMContentLoaded', () => {
  if (!window.katex) return;
  document.querySelectorAll('.math').forEach(e => {
    try { katex.render(e.textContent, e, { displayMode: e.classList.contains('display'), throwOnError: true }); }
    catch (err) { console.error('KaTeX:', err.message, e.textContent); }
  });
});
