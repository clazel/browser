// The TodoMVC snapshot for the probe (probe.js): whether the app has drawn
// its input, the items shown (each its label, `*` if the item has the class
// `completed`, `+` if its checkbox is checked), the count (the number the
// count label starts with: the frameworks word the rest differently), the
// selected filter and the URL's fragment.
window.clazelSnapshot = function () {
	'use strict';
	var norm = function (s) {
		return String(s).replace(/\s+/g, ' ').replace(/^ | $/g, '');
	};
	var items = [];
	var lis = document.querySelectorAll('.todo-list li');
	for (var i = 0; i < lis.length; i++) {
		var li = lis[i];
		var label = li.querySelector('label');
		var box = li.querySelector('.toggle');
		items.push(norm(label ? label.textContent : '?') +
			(/(^|\s)completed(\s|$)/.test(li.className) ? '*' : '') +
			(box && box.checked ? '+' : ''));
	}
	var count = document.querySelector('.todo-count');
	var selected = document.querySelector('.filters a.selected');
	return 'ready=' + (document.querySelector('.new-todo') ? 1 : 0) +
		'|items=' + items.join(',') +
		'|count=' + (count ? (norm(count.textContent).match(/^\d+/) || ['?'])[0] : '') +
		'|filter=' + (selected ? norm(selected.textContent) : '') +
		'|hash=' + location.hash;
};
