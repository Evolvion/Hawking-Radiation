/* Search the local replay inventory. Only decompress the open module. */
(() => {
  'use strict';
  const $ = id => document.getElementById(id);
  const el = (tag, text, cls) => {
    const node = document.createElement(tag);
    if (text !== undefined) node.textContent = text;
    if (cls) node.className = cls;
    return node;
  };
  const library = JSON.parse($('library').textContent);
  const modules = Object.keys(library);
  const families = new Map(), reverse = new Map(modules.map(k => [k,[]]));
  const norm = s => s.toLowerCase().replace(/^hawkingradiation\./,'').replace(/[\s._-]+/g,'');
  for (const id of modules) {
    const m = library[id];
    m.group = id.split(/(?<=[a-z])(?=[A-Z0-9.])/)[0];
    families.set(m.group,1+(families.get(m.group)||0));
    m.names = m.proofs.map(row=>norm(row[2]));
    m.terms = [norm(id), norm(m.title)];
    for(const parent of m.imports) reverse.get(parent).push(id);
  }
  for(const [name,n] of [...families].sort(([a],[b])=>a.localeCompare(b))) {
    $('group').add(new Option(name+' ('+n+')',name));
  }
  let active='', chosen=0, loading=0, results=[], limit=48;
  const details = id => {
    const m=library[id];
    return m.proofs.length+' named proof'+(m.proofs.length===1?'':'s')+' · '+m.lines+' lines';
  };
  function search() {
    const q=norm($('query').value), filter=$('group').value;
    results=[];
    for (const id of modules) {
      const m=library[id];
      if (filter && filter!==m.group) continue;
      const [name,title]=m.terms;
      const base = !q ? 0 : name===q ? 0 : name.startsWith(q) ? 2 : name.includes(q) ? 4 : title.includes(q) ? 5 : 6;
      if (base<6) results.push({id,rank:base,line:0});
      if(q) m.names.forEach((s,j)=>{
        const [line,kind,full]=m.proofs[j];
        const short=norm(full.split('.').pop());
        if(s.includes(q)) results.push({id,rank:s===q||short===q ? 1 : short.startsWith(q)?3:5,line,kind,full});
      });
    }
    results.sort((a,b)=>a.rank-b.rank);
    limit=48;
    $('results').scrollTop=0;
    showResults();
  }
  function showResults() {
    const nav=$('results');
    nav.replaceChildren();
    $('matches').textContent=results.length+' '+($('query').value ? 'match'+(results.length===1?'':'es') :
      'module'+(results.length===1?'':'s'));
    if(!results.length) nav.append(el('p','No match. Try a shorter name or reset the module filter.'));
    for (const item of results.slice(0,limit)) {
      const a=el('a');
      a.href='#'+item.id+(item.line?'-L'+item.line:'');
      a.dataset.module=item.id;
      a.append(el('strong',item.full || item.id), el('span',item.line ?
        item.id+' · '+item.kind+' · L'+item.line:details(item.id)));
      if(item.id===active && (!item.line||item.line===chosen)) a.setAttribute('aria-current','location');
      nav.append(a);
    }
    if(results.length>limit) {
      const b=el('button','Show more results');
      b.id='more'; b.type='button';
      b.addEventListener('click',()=>{
        const next=limit;
        limit+=48; showResults();
        nav.children[next].focus({preventScroll:true});
      });
      nav.append(b);
    }
  }
  function related(id,names) {
    const box=$(id);
    box.replaceChildren();
    if(!names.length) box.textContent='None in this project';
    for (const name of names) {
      const a=el('a',name); a.href='#'+name; box.append(a);
    }
  }
  function message(text) {
    $('status').textContent=text;
    $('status').hidden=!text;
  }
  function fillHeader(id) {
    const mod=library[id];
    $('module-name').textContent=id;
    $('module-summary').textContent=mod.title;
    $('raw').href=mod.file;
    const sel=$('statement');
    sel.replaceChildren(new Option('Top of source · '+details(id),'0'));
    for (const [line, , name] of mod.proofs) sel.add(new Option('L'+line+' · '+name, String(line)));
    $('connected').textContent='Imports ('+mod.imports.length+') · Used by ('+reverse.get(id).length+')';
    $('relations').open=false;
    related('imports',mod.imports); related('used-by',reverse.get(id));
  }
  function highlight(raw,node,depth) {
    // Every token is emitted as plain text. Preserve long numerical witnesses.
    if (raw.length>1800) { node.append(raw); return depth; }
    const parts=raw.split(/(\/-|-\/|--|\b(?:import|theorem|lemma|namespace|variable|def|structure|abbrev|noncomputable|section|open|end|where|by|have|let|apply|exact|intro|show|obtain|refine|fun|private|instance|inductive|example|from)\b|:=|→|↔|∀|∃)/);
    if(parts.length===1) {
      node.append(depth?el('i',raw):raw);
      return depth;
    }
    for(let i=0;i<parts.length;i++){
      const s=parts[i];
      if(!s) continue;
      if(!depth && s==='--') { node.append(el('i',parts.slice(i).join(''))); break; }
      if(s==='/-') depth++;
      if(depth) {
        node.append(el('i',s)); if(s==='-/') depth--;
      } else if(i%2) {
        node.append(/^[a-z]/.test(s)?el('b',s):el('span',s,'symbol'));
      } else node.append(s);
    }
    return depth;
  }
  async function source(id,version) {
    $('code').replaceChildren();
    $('code').setAttribute('aria-busy','true');
    try {
      const packed=atob($('src-'+id).textContent);
      const bytes=Uint8Array.from(packed,c=>c.charCodeAt(0));
      const stream=new Blob([bytes]).stream().pipeThrough(new DecompressionStream('deflate'));
      const value=await new Response(stream).text();
      if(version!==loading) return;
      const lines=value.replace(/\n$/,'').split('\n');
      if(lines.length!==library[id].lines) throw new Error('line count');
      const nodes=document.createDocumentFragment();
      let depth=0;
      lines.forEach((text,i)=>{
        const line=el('span',undefined,'line'), a=el('a',String(i+1),'line-no');
        a.href='#'+id+'-L'+(i+1);
        a.setAttribute('aria-label','Line '+(i+1));
        a.tabIndex=-1;
        line.append(a); depth=highlight(text,line,depth);
        nodes.append(line);
      });
      $('code').replaceChildren(nodes);
    } catch {
      message('This browser could not open the compressed source. Use the Source link to view the Lean file.');
    } finally {
      if(version===loading) $('code').removeAttribute('aria-busy');
    }
  }
  function selectLine(n) {
    const box=$('code'), mod=library[active];
    const ref=mod.passages?.[n] || mod.context;
    $('context').hidden=!ref;
    if(ref) {
      $('context').href=ref[0];
      $('context').textContent=ref[1]+' →';
    }
    box.querySelector('.chosen')?.classList.remove('chosen');
    const line=box.children[n-1];
    if(line) line.classList.add('chosen');
    box.scrollLeft=0;
    box.scrollTop=line?line.offsetTop-box.firstElementChild.offsetTop-45:0;
    const sel=$('statement');
    sel.querySelector('[data-custom]')?.remove();
    if(n && !library[active].proofs.some(([line])=>line===n)){
      const opt=new Option('Selected line '+n,String(n)); opt.dataset.custom='1'; sel.add(opt);
    }
    sel.value=String(n);
  }
  function open(href) {
    if(location.hash===href) navigate(true);
    else location.hash=href;
  }
  async function navigate(move) {
    const match=/^#([A-Za-z0-9_.]+)(?:-L([1-9]\d*))?$/.exec(location.hash);
    const valid=match && Object.hasOwn(library,match[1]);
    if(!valid && active) return;
    const id=valid?match[1]:'ExteriorClass';
    const line=valid?Number(match[2]||0):0;
    const version=++loading;
    message('');
    chosen=line<=library[id].lines?line:0;
    if(active!==id || !$('code').children.length) {
      active=id;
      fillHeader(id);
      await source(id,version);
    }
    if(version!==loading) return;
    if(line!==chosen) message('That line falls outside this file. Showing the beginning.');
    selectLine(chosen);
    for(const a of $('results').querySelectorAll('a')){
      if(a.dataset.module===id && (a.hash==='#'+id||a.hash==='#'+id+'-L'+chosen))
        a.setAttribute('aria-current','location');
      else a.removeAttribute('aria-current');
    }
    if(valid && move) {
      const anchor=matchMedia('(max-width:740px)').matches ? $('source') : $('browse');
      anchor.scrollIntoView({block:'start'});
      $('module-name').focus({preventScroll:true});
    }
  }
  $('statement').addEventListener('change',e=>open('#'+active+(+e.target.value?'-L'+e.target.value:'')));
  $('query').addEventListener('input',search);
  $('group').addEventListener('change',search);
  $('lookup').addEventListener('submit',e=>{
    e.preventDefault();
    const a=$('results').querySelector('a');
    if(a) open(a.hash);
  });
  $('clear').addEventListener('click',()=>{
    $('lookup').reset(); search(); $('query').focus();
  });
  $('permalink').addEventListener('click',async()=>{
    const url=new URL(location.href);
    url.hash=active+(chosen?'-L'+chosen:'');
    const address=url.protocol==='file:'?'lean.html'+url.hash:url.href;
    try{
      await navigator.clipboard.writeText(address);
      $('permalink').textContent='Copied';
      setTimeout(()=>{$('permalink').textContent='Copy link';},1500);
    }catch{message('Link to this source · '+address);}
  });
  document.addEventListener('click',e=>{
    const a=e.target.closest('a');
    if(a && a.hash && a.hash===location.hash && a.pathname===location.pathname &&
       !e.metaKey && !e.ctrlKey && !e.shiftKey && Object.hasOwn(library,a.hash.slice(1).split('-L')[0])) {
      e.preventDefault(); navigate(true);
    }
  });
  window.addEventListener('hashchange',()=>navigate(true));
  $('browse').hidden=false;
  search(); navigate(true);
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
