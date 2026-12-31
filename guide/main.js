/* Offline figures for Minimum scalar Hawking luminosity. Inputs are generated
   from the same profile and scattering table as the manuscript. */
(() => {
  'use strict';
  const $ = id => document.getElementById(id);
  const {profile, samples, planckWidth} = window.HAWKING;
  const put = (id, value) => { $(id).textContent = value; };
  const clamp = (x, lo, hi) => Math.min(hi, Math.max(lo, x));
  const times = n => Array.from({length: n}, (_, i) => i);
  const superDigits = n => String(n).split('').map(x => x === '-' ? '⁻' : '⁰¹²³⁴⁵⁶⁷⁸⁹'[x]).join('');
  const human = x => Math.abs(x) < .0001 ?
    Number(x.toExponential(3).split('e')[0]) + ' × 10' + superDigits(Number(x.toExponential(3).split('e')[1])) :
    x.toFixed(7).replace(/0+$/, '').replace(/\.$/, '');
  const buttons = id => Array.from($(id).querySelectorAll('button'));
  const press = (id, val) => buttons(id).forEach(b => b.setAttribute('aria-pressed', b.value === val));
  function onRange(id, group, callback) {
    const field = $(id);
    function apply(value) {
      field.value = value;
      buttons(group).forEach(b => b.setAttribute('aria-pressed', +b.value === +field.value));
      callback(+field.value);
    }
    field.addEventListener('input', () => apply(field.value));
    buttons(group).forEach(b => b.addEventListener('click', () => apply(b.value)));
    apply(field.value);
    return apply;
  }
  function point(event) {
    const svg = event.currentTarget;
    return new DOMPoint(event.clientX,event.clientY).matrixTransform(svg.getScreenCTM().inverse());
  }

  // The arc has monotonically increasing radii. Use the analytic core and
  // vacuum values outside it. The center of the horizon is excluded.
  const inside = profile[0], outside = profile[profile.length - 1];
  function fields(r) {
    if (r <= inside[0]) return [inside[1], 2 - 1/r];
    if (r >= outside[0]) return [1, outside[2]];
    const i = profile.findIndex(row => row[0] >= r);
    const lo = profile[i-1], hi = profile[i], t = (r - lo[0])/(hi[0] - lo[0]);
    return [1,2].map(j => lo[j] + t*(hi[j] - lo[j]));
  }
  const zones = [
    ['Event horizon', 'The horizon has unit radius in both geometries. Here the enclosed mass agrees, while the layer outside changes the normalization of time in the charged core.'],
    ['Charged core', 'The mass profile matches the extremal RN core. The lapse is constant and slightly below one because the exterior matter changes the redshift.'],
    ['Matter layer', 'Across this narrow band the lapse rises to one. The radial tension falls to zero at the outer edge, where the vacuum begins.'],
    ['Schwarzschild exterior', 'Outside the layer the mass stays constant and the lapse equals one. In RN the electric field continues to add to the enclosed mass.']
  ];
  const setRadius = onRange('radius', 'radial-stops', r => {
    const [a, m] = fields(r), pos = r.toFixed(2);
    const [name, description] = zones[r === 1 ? 0 : r < inside[0] ? 1 : r <= outside[0] ? 2 : 3];
    $('loc').setAttribute('transform','translate(' + 26*r + ' 0)');
    ['radius-out', 'field-radius', 'locator'].forEach(id => put(id, pos));
    put('layer-a', a.toFixed(5)); put('layer-m', m.toFixed(5));
    put('rn-m', (2 - 1/r).toFixed(5));
    put('zone', name); put('zone-copy', description);
    $('radius').setAttribute('aria-valuetext',pos + ' horizon radii, ' + name);
    $('disk-title').textContent = name + ' at radius ' + pos;
  });
  $('radial').addEventListener('click', e => {
    const p = point(e);
    setRadius(clamp(Math.hypot(p.x - 268, p.y - 172)/26, 1, 8).toFixed(2));
  });

  // SVG coordinates are generated only from local numeric inputs.
  const left = 75, right = 572, top = 23, bottom = 228;
  function plot(xLo, xHi, yLo, yHi, xs, ys) {
    const x = t => left + (t - xLo)*(right - left)/(xHi - xLo);
    const y = t => bottom - (t - yLo)*(bottom - top)/(yHi - yLo);
    const line = (x1,y1,x2,y2,css) => '<line class="'+css+'" x1="'+x1+'" x2="'+x2+'" y1="'+y1+'" y2="'+y2+'"/>';
    const label = (cx,cy,text,align='middle',css='') => '<text x="'+cx+'" y="'+cy+'" text-anchor="'+align+'" class="'+css+'">'+text+'</text>';
    let grid = '';
    for (const [t, s] of ys) {
      grid += line(left,y(t),right,y(t),t === 0 && yHi > 0 ? 'zero' : 'grid');
      grid += label(left - 10,y(t) + 5,s,'end');
    }
    for (const [t, s] of xs) {
      grid += line(x(t),top,x(t),bottom,'grid') + label(x(t),bottom + 25,s);
    }
    const curve = (rows, extra='') => '<polyline class="line '+extra+'" points="'+
      rows.map(([a,b]) => x(a).toFixed(2)+','+y(b).toFixed(2)).join(' ')+'"/>';
    return {x, y, grid, label, curve, line};
  }

  let model = 'limit-arc', measure = 'power';
  function compare() {
    const index = +$('temperature').value, width = measure === 'width', col = Number(width);
    const {tau, RN:rn} = samples[index], alt = samples[index][model];
    const arc = model === 'limit-arc', family = arc ? 'Cold arc' : 'Narrow layer';
    const title = width ? 'Width' : 'Power';
    press('measure',measure); press('family',model);
    put('family-heading', family);
    put('family-desc',arc ? 'The cold arc continued to positive temperature, before smoothing.' :
      'A smooth layer that concentrates at five horizon radii as the temperature falls.');
    put('temp-out',String(tau).replace('e-7',' × 10⁻⁷'));
    $('temperature').setAttribute('aria-valuetext','Temperature '+tau+', sample '+(index+1)+' of '+samples.length);
    put('measure-title', title+' slope relative to RN');
    put('slope-label', title+' slope');
    for (const [id, row] of [['base',rn], ['layer',alt]]) {
      put(id+'-power',(1+tau*row[0]).toFixed(8));
      put(id+'-width',(planckWidth*(1+tau*row[1])).toFixed(8));
      put(id+'-slope',row[col].toFixed(7));
    }
    // Subtract slopes before multiplying, avoiding cancellation for cold cases.
    const delta = 1e6*tau*(alt[col]-rn[col])/(1+tau*rn[col]);
    const more = delta > 0, number = Math.abs(delta);
    const digits = number >= 100 ? 1 : number >= 1 ? 2 : number >= .01 ? 4 : 6;
    put('delta',(more?'+':'−')+number.toFixed(digits)+' ppm');
    $('delta').parentElement.classList.toggle('loss',more && !width);
    put('interpretation',width ?
      'The upper-to-lower quartile ratio is '+(more?'larger':'smaller')+' than for RN.' :
      'The '+family.toLowerCase()+' emits '+(more?'more':'less')+' spherical power than RN at this temperature.');
    const xs = times(7).map(i => [i-7, '10'+superDigits(i-7)]);
    const ys = width ? [0,.003,.006,.009,.012] : [-.08,-.04,0,.04,.08];
    const labels = ys.map(v => [v,v===0?'0':(v>0?'':'−')+Math.abs(v).toFixed(width?3:2)]);
    const {grid,x,y,curve,line,label} = plot(-7,-1,ys[0],ys[ys.length-1],xs,labels);
    const rows = samples.map(r => [Math.log10(r.tau),r[model][col]-r.RN[col]]);
    const [t,value] = rows[index], cx=x(t), cy=y(value);
    const valueText = (value > 0?'+':'−')+Math.abs(value).toFixed(6);
    let chart = grid + curve(rows);
    chart += line(cx,top,cx,bottom,'zero');
    for (const [a,b] of rows) chart+='<circle cx="'+x(a)+'" cy="'+y(b)+'" r="4.3" stroke="#006e74" fill="white" stroke-width="2"/>';
    chart += '<circle cx="'+cx+'" cy="'+cy+'" r="7.5" stroke="white" stroke-width="2.5" fill="#ac451f"/>';
    chart += label(cx+(cx>365?-12:12),cy+(cy<75?37:-19),valueText,cx>365?'end':'start','callout');
    chart += label((left+right)/2,287,'Temperature τ   ·   logarithmic scale');
    $('power-plot').innerHTML = chart;
    put('power-desc',family+' minus RN at 14 temperatures. '+(width ?
      'Positive values mean a wider spectrum.' : 'Below zero the layer emits less spherical power.'));
  }
  ['family','measure'].forEach(id => buttons(id).forEach(b => b.addEventListener('click',() => {
    if(id==='family') model=b.value;
    else measure=b.value;
    compare();
  })));
  const setTemp = onRange('temperature','temp-stops',compare);
  $('power-plot').addEventListener('click',e => {
    const logTau = -7+6*(point(e).x-left)/(right-left);
    const dist = samples.map(row => Math.abs(Math.log10(row.tau)-logTau));
    setTemp(dist.indexOf(Math.min(...dist)));
  });

  // Integrated loss for T(k) = min(1, f(z)/f(k)), f(k)=k/expm1(k).
  // z > 5 on the plotted domain. The geometric series for each tail
  // converges rapidly. Keep the 1/n^2 and z/n pieces separate.
  function tails(z) {
    const q = Math.exp(-z);
    let s = 0, qn = q;
    for(let n=1;n<=12;n++){
      s += qn/(n*n);
      qn *= q;
    }
    return s - z*Math.log1p(-q);
  }
  const logf = k => k === 0 ? 0 : Math.log(k) - Math.log(Math.expm1(k));
  function waves() {
    const l=+$('mode').value, tau=+$('wave-tau').value;
    const pi2=Math.PI**2, M=pi2*(2+tau+6*l*(l+1))/(3*tau);
    let lo=5, hi=2+Math.sqrt(2*M);
    for(let i=0;i<60;i++){
      const z=(lo+hi)/2, loss=z*z/2-z+pi2/6-tails(z);
      if(loss<M) lo=z;
      else hi=z;
    }
    const z=(lo+hi)/2, logm=logf(z);
    const bound=60*(2*l+1)*(z*Math.exp(logm)+tails(z))/(pi2*tau*tau);
    put('wave-out',tau.toFixed(2)); put('budget',M.toFixed(5)); put('meeting',z.toFixed(5));
    put('bound-label', l===0?'Lower bound on spherical power':l===1?'Gap lower bound 𝒢(τ)':'Lower bound from this mode');
    put('bound','≈ '+human(bound));
    put('bound-desc', l===0 ?
      'For the spherical mode the paper proves a stronger lower bound of 1 + τ/8.' :
      l===1 && tau===.9 ?
        'The supplement proves that the difference between the two infima exceeds 0.038 at this temperature.' :
        'This mode alone adds at least the relaxed minimum to spherical power, in units of four times blackbody power.');
    const log10 = a => a/Math.LN10;
    const end=1.35*z, step=Math.ceil(-log10(logf(end))/4);
    const cols=times(5).map(i=>[i*z/3, (i*z/3).toFixed(z<25?1:0)]);
    const ticks=times(5).map(i=>[-i*step, i?'10'+superDigits(-i*step):'1']);
    const {grid,x,y,curve,line,label} = plot(0,end,-4*step,0,cols,ticks);
    const ks=times(271).map(i=>i*z/200);
    let graph=grid + line(x(z),top,x(z),bottom,'zero');
    graph+=curve(ks.map(k=>[k,log10(logf(k))]),'thermal');
    graph+=curve(ks.map(k=>[k,log10(Math.min(0,logm-logf(k)))]));
    graph+=curve(ks.map(k=>[k,log10(Math.min(logm,logf(k)))]),'product');
    graph+=label(x(z)-10,top+22,'z','end','callout');
    graph+='<circle cx="'+x(z)+'" cy="'+y(log10(logm))+'" r="5" fill="#ac451f" stroke="#fff" stroke-width="2"/>';
    graph+=label((left+right)/2,287,'Frequency k = ω / T<tspan dy="4" font-size=".78em">H</tspan>');
    $('wave-plot').innerHTML=graph;
    $('wave-plot').setAttribute('aria-label','Mode '+l+', temperature '+tau+
      '. The product of transmission and thermal weight is constant up to k = '+z.toFixed(3)+', then falls along the thermal curve. Logarithmic vertical axis.');
  }
  $('mode').addEventListener('change',waves);
  onRange('wave-tau','wave-stops',waves);
})();

/* Evolvion guide interface */
;(() => {
  if (typeof document === 'undefined' || !document.currentScript || document.getElementById('evg-assets')) return
  const css = document.createElement('link'), js = document.createElement('script')
  css.id = 'evg-assets'
  css.rel = 'stylesheet'
  css.href = 'guide/evolvion.css?v=f3889b6a3647'
  js.src = 'guide/evolvion.js?v=f3889b6a3647'
  document.head.append(css, js)
})()
/* End Evolvion guide interface */
