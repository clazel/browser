// The HN snapshot for the probe (probe.js): each comment's author, with
// `/c` if it is collapsed and `/h` if it is hidden, and each toggle's label
// (the en dash written `-`, so the report stays ASCII).
window.clazelSnapshot = function () {
	'use strict';
	var rows = document.querySelectorAll('tr.athing.comtr');
	var who = [];
	var labels = [];
	for (var i = 0; i < rows.length; i++) {
		var tr = rows[i];
		var user = tr.querySelector('.hnuser');
		var togg = tr.querySelector('a.togg');
		who.push((user ? user.textContent : '?') +
			(tr.classList.contains('coll') ? '/c' : '') +
			(tr.classList.contains('noshow') ? '/h' : ''));
		labels.push(togg ? window.clazelNorm(togg.textContent).replace(/–/g, '-') : '?');
	}
	return 'rows=' + who.join(',') + '|labels=' + labels.join(',');
};
