// The runner's testharnessreport.js (tests/wpt_html.rs). WPT lets each
// browser supply this file; this one turns the harness's output to the page
// off (the runner reads the results instead) and records every result in
// `__clazel_results`, one line each: "test<TAB>status<TAB>name: message", then
// "harness<TAB>status<TAB>message" when the harness completes.
setup({ output: false });
var __clazel_results = "";
var __clazel_done = false;
add_result_callback(function (test) {
  __clazel_results += "test\t" + test.status + "\t" + test.name + ": " +
    (test.message === null || test.message === undefined ? "" : test.message) + "\n";
});
add_completion_callback(function (tests, status) {
  __clazel_results += "harness\t" + status.status + "\t" +
    (status.message === null || status.message === undefined ? "" : status.message) + "\n";
  __clazel_done = true;
});
