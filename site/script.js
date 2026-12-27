// Progressive enhancement only: copy buttons and interactive 16-slot ring buffer demo.
(function () {
  var statusTimers = [];
  var statusEl = document.getElementById('copy-status');

  document.querySelectorAll('#install button[data-copy]').forEach(function (btn) {
    var original = btn.textContent;
    btn.addEventListener('click', function () {
      var text = btn.getAttribute('data-copy');
      if (!navigator.clipboard || !navigator.clipboard.writeText) {
        btn.textContent = 'Select text';
        setTimeout(function () { btn.textContent = original; }, 1800);
        return;
      }
      navigator.clipboard.writeText(text).then(function () {
        btn.textContent = 'Copied';
        if (statusEl) {
          statusEl.textContent = 'Copied: ' + text;
          statusTimers.forEach(clearTimeout);
          statusTimers = [setTimeout(function () { statusEl.textContent = ''; }, 2500)];
        }
        setTimeout(function () { btn.textContent = original; }, 1600);
      }).catch(function () {
        btn.textContent = 'Copy failed';
        setTimeout(function () { btn.textContent = original; }, 1600);
      });
    });
  });

  // 16-slot Ring Buffer Visualizer mirroring src/main.rt and specs/Lib.antt
  var CAP = 16;
  var slotsEl = document.getElementById('ring-slots');
  if (!slotsEl) return;

  var state = {
    slots: new Array(CAP).fill(0),
    head: 0,
    len: 0,
    nextVal: 5
  };

  var inputEl = document.getElementById('ring-value');
  var pushBtn = document.getElementById('ring-push');
  var popBtn = document.getElementById('ring-pop');
  var demoBtn = document.getElementById('ring-wrap-demo');
  var resetBtn = document.getElementById('ring-reset');
  var invEl = document.getElementById('ring-invariant');
  var idxEl = document.getElementById('ring-indices');
  var walkEl = document.getElementById('ring-walk');
  var msgEl = document.getElementById('ring-msg');

  function walk(slots, head, len) {
    var out = [];
    for (var i = 0; i < len; i++) {
      out.push(slots[(head + i) % CAP]);
    }
    return out;
  }

  function setMsg(text, ok) {
    msgEl.textContent = text;
    msgEl.className = ok ? 'ring-msg ok' : 'ring-msg';
  }

  function render() {
    var tailNext = (state.head + state.len) % CAP;
    slotsEl.innerHTML = '';

    for (var i = 0; i < CAP; i++) {
      var dist = (i - state.head + CAP) % CAP;
      var isFilled = dist < state.len;
      var isHead = i === state.head;
      var isNext = i === tailNext && state.len < CAP;

      var li = document.createElement('li');
      li.className = 'slot' + (isFilled ? ' filled' : '') + (isHead ? ' head' : '') + (isNext ? ' tail-next' : '');

      var idx = document.createElement('span');
      idx.className = 'slot-idx';
      idx.textContent = i;

      var val = document.createElement('span');
      val.className = 'slot-val';
      val.textContent = isFilled ? String(state.slots[i]) : '\u00b7';

      var tag = document.createElement('span');
      tag.className = 'slot-tag';
      tag.textContent = isHead ? 'head' : (isNext ? 'next' : '');

      li.appendChild(idx);
      li.appendChild(val);
      li.appendChild(tag);
      slotsEl.appendChild(li);
    }

    var ok = state.head < CAP && state.len <= CAP;
    invEl.textContent = 'head=' + state.head + ' < 16 \u00d7 len=' + state.len + ' \u2264 16 (' + (ok ? 'holds' : 'broken') + ')';
    idxEl.textContent = '(head + len) % 16 = ' + tailNext;
    var list = walk(state.slots, state.head, state.len);
    walkEl.textContent = '[' + list.join(', ') + ']';
  }

  pushBtn.addEventListener('click', function () {
    var raw = Number(inputEl.value);
    var value = Number.isFinite(raw) ? Math.max(0, Math.min(4294967295, Math.floor(raw))) : state.nextVal;
    if (state.len === CAP) {
      setMsg('push(' + value + ') \u2192 false (full: length old = 16, buffer unchanged)', false);
      return;
    }
    var writeAt = (state.head + state.len) % CAP;
    state.slots[writeAt] = value;
    state.len += 1;
    state.nextVal = value + 1;
    inputEl.value = String(state.nextVal);
    setMsg('push(' + value + ') \u2192 true (wrote slot ' + writeAt + ', appended to walk)', true);
    render();
  });

  popBtn.addEventListener('click', function () {
    if (state.len === 0) {
      setMsg('pop() \u2192 None (empty: length old = 0, buffer unchanged)', false);
      return;
    }
    var value = state.slots[state.head];
    var oldHead = state.head;
    state.head = (state.head + 1) % CAP;
    state.len -= 1;
    setMsg('pop() \u2192 Some(' + value + ') (read slot ' + oldHead + ', head moved to ' + state.head + ')', true);
    render();
  });

  demoBtn.addEventListener('click', function () {
    state.slots = new Array(CAP).fill(0);
    state.slots[14] = 24;
    state.slots[15] = 25;
    state.slots[0] = 10;
    state.head = 14;
    state.len = 3;
    state.nextVal = 11;
    inputEl.value = '11';
    setMsg('Loaded walk_wraps example from proofs/Examples.antt: walk slots 14 3 = [24, 25, 10]', true);
    render();
  });

  resetBtn.addEventListener('click', function () {
    state.slots = new Array(CAP).fill(0);
    state.head = 0;
    state.len = 0;
    state.nextVal = 5;
    inputEl.value = '5';
    setMsg('Ring::new() \u2192 []', true);
    render();
  });

  // Start in the exact state from main() after pushing 5, 6, 7 and popping 5
  state.slots[0] = 5;
  state.slots[1] = 6;
  state.slots[2] = 7;
  state.head = 1;
  state.len = 2;
  state.nextVal = 8;
  inputEl.value = '8';
  setMsg('Initial state mirrors main(): pushed 5, 6, 7, popped 5 \u2192 len = 2, walk = [6, 7].', true);
  render();
})();
