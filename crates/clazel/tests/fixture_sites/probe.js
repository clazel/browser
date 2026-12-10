// The test's probe (tests/fixture_sites.rs): served after a fixture's own
// scripts, it reports what the test checks by writing it into
// document.title, which the renderer sends to the kernel as `Title` (the
// only way a page's state leaves its sandbox other than a navigation or a
// fetch). It is not part of any fixture.
//
// The report is `focus=WHAT|KEY=VALUE|...`: WHAT names the focused element
// (tag, classes, its text or input type, and the label of the list item it
// is in), and the rest is the fixture's `snapshot()`, defined before this
// file runs. The report is written every 20 ms when it changed. A snapshot
// that throws is reported as `probe-error=MESSAGE`.
(function () {
	'use strict';
	function norm(s) {
		return String(s).replace(/\s+/g, ' ').replace(/^ | $/g, '');
	}
	window.clazelNorm = norm;
	function context(el) {
		for (var n = el; n && n.nodeType === 1; n = n.parentNode) {
			if (n.tagName === 'LI' || n.tagName === 'TR') {
				var l = n.querySelector('label, .hnuser');
				return l ? '@' + norm(l.textContent) : '';
			}
		}
		return '';
	}
	function describe(el) {
		if (!el || el === document.body || el === document.documentElement) {
			return 'none';
		}
		var d = el.tagName.toLowerCase();
		var cls = norm(el.className || '');
		if (cls) {
			d += '.' + cls.split(' ').join('.');
		}
		var t = el.tagName === 'INPUT' ? (el.getAttribute('type') || 'text') : norm(el.textContent).slice(0, 24);
		return d + '[' + t + ']' + context(el);
	}
	var last = null;
	function report() {
		var s;
		try {
			s = 'focus=' + describe(document.activeElement) + '|' + window.clazelSnapshot();
		} catch (e) {
			s = 'probe-error=' + norm(e && e.message);
		}
		if (s !== last) {
			last = s;
			document.title = s;
		}
	}
	setInterval(report, 20);
	report();
})();
