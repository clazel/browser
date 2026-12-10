// The startup module of the Wikipedia-shaped fixture: written for this
// project (MIT, as the repository), shaped like MediaWiki's ResourceLoader
// startup (`load.php?modules=startup`), not copied from it. It defines
// `mw` (config, a module loader, hooks, a storage wrapper), registers the
// page's modules, loads the ones RLPAGEMODULES names by inserting script
// elements, and then runs the RLQ queue the page's inline scripts filled.
(function () {
	'use strict';

	var registry = {};
	var queue = [];
	var base = (function () {
		var scripts = document.getElementsByTagName('script');
		for (var i = 0; i < scripts.length; i++) {
			var src = scripts[i].getAttribute('src') || '';
			if (/startup\.js(\?|$)/.test(src)) {
				return src.replace(/startup\.js.*$/, '');
			}
		}
		return '';
	}());

	function Map() {
		this.values = Object.create(null);
	}
	Map.prototype.get = function (key, fallback) {
		if (key === undefined) {
			return this.values;
		}
		return key in this.values ? this.values[key] : (fallback === undefined ? null : fallback);
	};
	Map.prototype.set = function (key, value) {
		if (typeof key === 'object') {
			for (var k in key) {
				if (Object.prototype.hasOwnProperty.call(key, k)) {
					this.values[k] = key[k];
				}
			}
			return true;
		}
		this.values[key] = value;
		return true;
	};
	Map.prototype.exists = function (key) {
		return key in this.values;
	};

	var hooks = Object.create(null);
	function hook(name) {
		var list = hooks[name] || (hooks[name] = { fns: [], fired: null });
		return {
			add: function (fn) {
				list.fns.push(fn);
				if (list.fired) {
					fn.apply(null, list.fired);
				}
				return this;
			},
			fire: function () {
				list.fired = Array.prototype.slice.call(arguments);
				for (var i = 0; i < list.fns.length; i++) {
					list.fns[i].apply(null, list.fired);
				}
				return this;
			}
		};
	}

	function state(name) {
		return registry[name] ? registry[name].state : null;
	}

	function ready(names) {
		for (var i = 0; i < names.length; i++) {
			if (state(names[i]) !== 'ready') {
				return false;
			}
		}
		return true;
	}

	function flush() {
		var waiting = queue;
		queue = [];
		for (var i = 0; i < waiting.length; i++) {
			var w = waiting[i];
			if (ready(w.names)) {
				w.fn();
			} else {
				queue.push(w);
			}
		}
	}

	function execute(name) {
		var m = registry[name];
		if (!m || m.state !== 'loaded' || !ready(m.dependencies)) {
			return;
		}
		m.state = 'executing';
		try {
			m.script(window.jQuery, window.jQuery, null, { exports: {} });
			m.state = 'ready';
		} catch (e) {
			m.state = 'error';
			mw.log.error(e);
		}
		for (var other in registry) {
			execute(other);
		}
		flush();
	}

	function load(names) {
		for (var i = 0; i < names.length; i++) {
			var m = registry[names[i]];
			if (!m || m.state !== 'registered') {
				continue;
			}
			load(m.dependencies);
			m.state = 'loading';
			if (m.file) {
				var s = document.createElement('script');
				s.src = base + m.file;
				document.head.appendChild(s);
			} else {
				m.state = 'loaded';
				m.script = function () {};
				execute(names[i]);
			}
		}
	}

	var mw = window.mw = window.mediaWiki = {
		config: new Map(),
		messages: new Map(),
		hook: hook,
		now: function () {
			return Date.now();
		},
		log: {
			warn: function (msg) {
				console.warn(msg);
			},
			error: function (e) {
				console.error(e && e.message ? e.message : e);
			}
		},
		user: {
			tokens: new Map(),
			options: new Map()
		},
		storage: {
			get: function (key) {
				try {
					return window.localStorage.getItem(key);
				} catch (e) {
					return false;
				}
			},
			set: function (key, value) {
				try {
					window.localStorage.setItem(key, value);
					return true;
				} catch (e) {
					return false;
				}
			},
			remove: function (key) {
				try {
					window.localStorage.removeItem(key);
					return true;
				} catch (e) {
					return false;
				}
			}
		},
		loader: {
			register: function (list) {
				for (var i = 0; i < list.length; i++) {
					registry[list[i][0]] = {
						version: list[i][1],
						dependencies: list[i][2] || [],
						file: list[i][3] || null,
						state: 'registered'
					};
				}
			},
			state: function (states) {
				for (var name in states) {
					if (!registry[name]) {
						registry[name] = { dependencies: [], state: states[name] };
					} else {
						registry[name].state = states[name];
					}
				}
				flush();
			},
			getState: state,
			impl: function (declare) {
				var d = declare();
				var name = d[0];
				if (!registry[name]) {
					registry[name] = { dependencies: [], state: 'registered' };
				}
				registry[name].script = d[1];
				registry[name].state = 'loaded';
				execute(name);
			},
			implement: function (name, script) {
				mw.loader.impl(function () {
					return [name, script];
				});
			},
			load: function (names) {
				load(typeof names === 'string' ? [names] : names);
			},
			using: function (names, fn) {
				names = typeof names === 'string' ? [names] : names;
				queue.push({ names: names, fn: fn });
				load(names);
				flush();
			}
		}
	};

	mw.config.set(window.RLCONF || {});
	mw.loader.register([
		['user.options', 'a1', []],
		['site', 'b2', [], 'site.js'],
		['mediawiki.page.ready', 'c3', []],
		['mediawiki.toc', 'd4', ['mediawiki.page.ready'], 'toc.js']
	]);
	mw.loader.state(window.RLSTATE || {});
	mw.loader.state({ startup: 'ready' });

	// The queue the page's inline scripts filled before `mw` existed, then
	// every later push, run at once.
	var rlq = window.RLQ || [];
	window.RLQ = { push: function (fn) {
		fn();
	} };
	for (var i = 0; i < rlq.length; i++) {
		rlq[i]();
	}
	mw.loader.load(window.RLPAGEMODULES || []);
}());
