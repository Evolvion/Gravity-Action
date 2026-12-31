(() => {
  'use strict';
  const query = document.getElementById('find');
  const groups = [...document.querySelectorAll('.group')];
  const status = document.getElementById('total');
  const normalize = s => s.toLowerCase().replace(/[\s._-]+/g,'');
  const filter = () => {
    const term = normalize(query.value);
    let count = 0;
    for (const group of groups) {
      const title = normalize(group.firstElementChild.textContent + " " + group.dataset.topic);
      const links = [...group.querySelectorAll('[data-module]')];
      const match = title.includes(term);
      for (const link of links) {
        link.hidden = !match && !normalize(link.dataset.module + '.' + link.textContent).includes(term);
        if (!link.hidden) count++;
      }
      group.hidden = !match && links.every(link => link.hidden);
    }
    status.textContent = count + (count === 1 ? ' result' : ' results');
  };
  query.addEventListener('input',filter);
  function show() {
    const id = location.hash.slice(1);
    document.querySelectorAll('.index a').forEach(a => {
      if (a.hash.slice(1) === id) a.setAttribute('aria-current','location');
      else a.removeAttribute('aria-current');
    });
    const target = document.getElementById(id);
    if (target?.classList.contains('line')) target.closest('pre').scrollLeft = 0;
  }
  window.addEventListener('hashchange',show);
  filter();
  show();
})();

/* Evolvion guide interface */
;(() => {
  if (typeof document === 'undefined' || !document.currentScript || document.getElementById('evg-assets')) return
  const css = document.createElement('link'), js = document.createElement('script')
  css.id = 'evg-assets'
  css.rel = 'stylesheet'
  css.href = 'guide/evolvion.css?v=537979d9fe3f'
  js.src = 'guide/evolvion.js?v=537979d9fe3f'
  document.head.append(css, js)
})()
/* End Evolvion guide interface */
