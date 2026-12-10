// The Wikipedia-shaped page's snapshot for the probe (probe.js): which
// load of the page this is (a counter the snapshot keeps in localStorage,
// so a reload shows), whether the client-js class took, the modules that
// are ready, whether the table of contents is hidden, its checkbox, and
// what is stored.
(function () {
	'use strict';
	var KEY = 'clazel-fixture-loads';
	var load = (parseInt(localStorage.getItem(KEY), 10) || 0) + 1;
	localStorage.setItem(KEY, String(load));
	window.clazelSnapshot = function () {
		var html = document.documentElement;
		var ready = [];
		var names = ['startup', 'user.options', 'site', 'mediawiki.toc'];
		for (var i = 0; i < names.length; i++) {
			if (window.mw && mw.loader.getState(names[i]) === 'ready') {
				ready.push(names[i]);
			}
		}
		var toc = document.getElementById('toc');
		var box = document.getElementById('toctogglecheckbox');
		return 'load=' + load +
			'|client=' + (html.classList.contains('client-js') ? 'js' : 'nojs') +
			'|ready=' + ready.join(',') +
			'|toc=' + (toc && toc.classList.contains('tochidden') ? 'hidden' : 'shown') +
			'|checked=' + (box && box.checked ? 1 : 0) +
			'|stored=' + (localStorage.getItem('mwclient-hidetoc') || '');
	};
}());
