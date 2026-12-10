// Collapsing comments on an item page: written for this project (MIT, as
// the repository), shaped like the link aggregator's own script. Each
// comment is a `tr.athing.comtr` whose `td.ind` says how deep it is (its
// `indent` attribute); its subtree is the rows after it that are deeper.
// The toggle `a.togg` collapses the comment (the row gets `coll`, its
// subtree `noshow`) and then reads `[N more]`, N counting the comment and
// every reply under it; toggling again shows the subtree, except what sits
// under a reply that is itself still collapsed.
(function () {
	'use strict';

	var MINUS = '[–]';

	function comments() {
		return Array.prototype.slice.call(document.querySelectorAll('tr.athing.comtr'));
	}

	function indent(tr) {
		var td = tr.querySelector('td.ind');
		return td ? parseInt(td.getAttribute('indent'), 10) || 0 : 0;
	}

	function row(el) {
		while (el && !(el.tagName === 'TR' && el.classList.contains('comtr'))) {
			el = el.parentNode;
		}
		return el;
	}

	// The rows under `tr`, in order.
	function kids(tr) {
		var all = comments();
		var at = all.indexOf(tr);
		var depth = indent(tr);
		var out = [];
		for (var i = at + 1; i < all.length && indent(all[i]) > depth; i++) {
			out.push(all[i]);
		}
		return out;
	}

	function toggle(tr) {
		var under = kids(tr);
		var link = tr.querySelector('a.togg');
		if (tr.classList.contains('coll')) {
			tr.classList.remove('coll');
			// Show each row unless a collapsed row above it, inside this
			// subtree, still hides it.
			var hiddenBelow = Infinity;
			for (var i = 0; i < under.length; i++) {
				var d = indent(under[i]);
				if (d <= hiddenBelow) {
					hiddenBelow = Infinity;
					under[i].classList.remove('noshow');
					if (under[i].classList.contains('coll')) {
						hiddenBelow = d;
					}
				}
			}
			link.textContent = MINUS;
		} else {
			tr.classList.add('coll');
			for (var j = 0; j < under.length; j++) {
				under[j].classList.add('noshow');
			}
			link.textContent = '[' + (under.length + 1) + ' more]';
		}
	}

	var links = document.querySelectorAll('a.togg');
	for (var k = 0; k < links.length; k++) {
		links[k].addEventListener('click', function (e) {
			e.preventDefault();
			toggle(row(e.currentTarget));
		});
	}
})();
