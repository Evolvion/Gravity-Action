/* Offline illustrations. The direction slider varies the split in Section 6. */
(() => {
  'use strict';
  const byId = id => document.getElementById(id);
  const fields = ['dim', 'order', 'weight', 'budget'].map(byId);
  const describe = () => {
    const [D, order, weight, total] = fields.map(el => el.value === 'inf' ? Infinity : +el.value);
    const verdict = byId('verdict'), reason = byId('reason');
    const qualifies = [];
    if (order <= 4) qualifies.push('Order at most four suffices in this dimension.');
    if (weight < D + 2) qualifies.push('The weight is strictly below ' + (D + 2) + '.');
    if (total <= (D === 4 ? 19 : 14)) {
      qualifies.push(D === 4
        ? 'The total count is covered through 19. Odd counts vanish in four dimensions.'
        : 'The total count is covered through 3D + 5 = 14.');
    }
    if (qualifies.length) {
      verdict.textContent = 'An action is guaranteed';
      verdict.dataset.kind = 'safe';
      reason.textContent = qualifies.join(' ');
    } else if (D === 4 && total >= 30 && order >= 5 && weight >= 6) {
      verdict.textContent = 'A counterexample fits';
      verdict.dataset.kind = 'fails';
      reason.textContent = 'The cubic Weyl example in Section 7 has order five, weight six and total count 30. Some equations within these bounds can still have an action.';
    } else {
      verdict.textContent = 'The bounds leave this open';
      verdict.dataset.kind = 'open';
      reason.textContent = 'For a particular equation, apply the uniform rescaling identity at every metric. These bounds alone give no verdict.';
    }
  };
  fields.forEach(el => el.addEventListener('change', describe));
  for (const [id, values] of Object.entries({
    safe:[4,4,'inf','inf'], openCase:[4,5,6,20], witness:[4,5,6,30]
  })) {
    byId(id).addEventListener('click', () => {
      fields.forEach((el,i) => { el.value = values[i]; });
      describe();
    });
  }
  describe();

  // In U / ⟨p⟩ the images of q_b and q_d are the coordinate axes.
  // The image of q_c lies on the line through (−1,−s).
  const split = byId('split');
  function directions() {
    const s = Number(split.value), collapsed = s === 0;
    const dx = 132 / Math.hypot(1, s), dy = s * dx;
    byId('q-line').setAttribute('d', `M${230-dx} ${122+dy}L${230+dx} ${122-dy}`);
    byId('q-label').setAttribute('x', 220-dx);
    byId('q-label').setAttribute('y', 141+dy);
    byId('plane-desc').textContent = collapsed
      ? 'The line through q c coincides with the horizontal line through q b.'
      : 'The lines through q b and q d are the axes. The line through q c has slope ' + s + '.';
    byId('s-value').value = s.toFixed(2);
    byId('mixed').value = collapsed ? '0 = 0' : (s === 0.5 ? '' : Number((2*s).toFixed(2))) + 'm = 0';
    byId('m-value').value = collapsed ? 'm is free' : 'm = 0';
    byId('split-reason').textContent = collapsed
      ? 'Two lines coincide. At this tuple the equations leave m free. A family of nearby inputs would supply the missing constraint.'
      : 'Three distinct directions force the quadratic to vanish on the entire plane.';
    byId('two-lines').setAttribute('aria-pressed', String(collapsed));
    byId('three-lines').setAttribute('aria-pressed', String(!collapsed));
  }
  split.addEventListener('input', directions);
  byId('two-lines').addEventListener('click', () => { split.value = 0; directions(); });
  byId('three-lines').addEventListener('click', () => { split.value = 1; directions(); });
  directions();

  const slider = byId('wave');
  const response = k => (1 - k*k) ** 2;
  const point = k => [37+423*k, 204-186*response(k)];
  byId('curve').setAttribute('d', Array.from({length:101}, (_,i) =>
      (i === 0 ? 'M' : 'L') + point(i/100).join(' ')).join(' '));
  function graph() {
    const k = +slider.value/100, [x, y] = point(k);
    byId('k').value = k.toFixed(2);
    byId('norm').value = (k*k-1).toFixed(4).replace('-', '−');
    byId('response').value = response(k).toFixed(4);
    byId('guide').setAttribute('d','M37 '+y+' H'+x+' V204');
    byId('marker').setAttribute('cx', x);
    byId('marker').setAttribute('cy', y);
  }
  slider.addEventListener('input', graph);
  byId('rest').addEventListener('click', () => { slider.value=0; graph(); });
  byId('null').addEventListener('click', () => { slider.value=100; graph(); });
  graph();

  const T = [520,816,444,93,536,653,46,369,126,17,565,34];
  const buttons = T.map((value,i) => {
    const el = document.createElement('button');
    el.type='button';
    el.textContent = i;
    el.setAttribute('aria-label','Use label '+i);
    el.addEventListener('click', () => compare(i));
    byId('legs').appendChild(el);
    return el;
  });
  function compare(i) {
    const residue = (T[i]-T[0]+1009)%1009;
    buttons.forEach((el,j) => el.setAttribute('aria-pressed',String(i===j)));
    byId('other').textContent = 'T'+String(i).split('').map(s=>'₀₁₂₃₄₅₆₇₈₉'[+s]).join('');
    byId('score').value = T[i];
    byId('delta').value = residue;
    byId('comparison').textContent = i === 0
      ? 'The same leg is selected twice. Choose another leg to test exchange.'
      : 'T'+i+' − T₀ is '+residue+' modulo 1009. These two integer coefficients cannot be equal.';
  }
  compare(1);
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
