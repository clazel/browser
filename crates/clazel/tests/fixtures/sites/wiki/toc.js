// The table of contents module of the Wikipedia-shaped fixture: written for
// this project (MIT, as the repository), shaped like MediaWiki's
// `mediawiki.toc` (a checkbox toggles the list; the choice is remembered),
// not copied from it. The choice is kept in localStorage under
// `mwclient-hidetoc`, so it survives a reload.
mw.loader.implement('mediawiki.toc', function () {
	'use strict';
	var KEY = 'mwclient-hidetoc';
	var toc = document.getElementById('toc');
	if (!toc) {
		return;
	}
	var box = toc.querySelector('.toctogglecheckbox');
	function apply(hidden) {
		toc.classList.toggle('tochidden', hidden);
		box.checked = hidden;
		box.setAttribute('aria-expanded', hidden ? 'false' : 'true');
	}
	apply(mw.storage.get(KEY) === '1');
	box.addEventListener('change', function () {
		var hidden = box.checked;
		apply(hidden);
		if (hidden) {
			mw.storage.set(KEY, '1');
		} else {
			mw.storage.remove(KEY);
		}
		mw.hook('wikipage.tableOfContents.toggled').fire(hidden);
	});
	mw.hook('wikipage.tableOfContents').fire(toc);
});
