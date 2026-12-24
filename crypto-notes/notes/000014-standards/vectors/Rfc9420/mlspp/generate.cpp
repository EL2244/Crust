// Usage, where D is the source of D++ 10.1.6 and OpenSSL 3 has its headers installed:
// M=$D/mlspp; c++ -std=c++17 -O1 -DWITH_OPENSSL3 -DDISABLE_GREASE $(printf ' -I%s' {$D,$M,$M/lib/*}/include)
// generate.cpp $M/src/*.cpp $M/lib/*/src/*.cpp -lcrypto -o generate && ./generate KIND > KIND.json
// generate KIND: prints vectors computed by mlspp, in the JSON format of the MLS working group's test vectors.
// generate verify < FILE: says whether mlspp, as the passive client, accepts each history in the file.
// The choices in a history come from std::mt19937, and keys from the library's own generator, so that most files
// are new in each run.
#include <dpp/nlohmann/json.hpp>
#include <iostream>
#include <mls/state.h>
#include <mls_vectors/mls_vectors.h>
#include <random>
#include <set>
using namespace mlspp;
using namespace mls_vectors;
using json = nlohmann::json;

json hex(const bytes& b) { return to_hex(b); }
template <typename T> json tls_hex(const T& x) { return to_hex(tls::marshal(x)); }
template <typename T, typename F> json each(const T& xs, F f) {
  auto out = json::array();
  for (const auto& x : xs) out.push_back(f(x));
  return out;
}
#define H(f) { #f, hex(v.f) }
#define K(f) { #f, hex(v.f.data) }
#define T(f) { #f, tls_hex(v.f) }
#define N(f) { #f, v.f }
#define SUITE { "cipher_suite", int(v.cipher_suite.cipher_suite()) }

json node(const std::optional<NodeIndex>& n) { return n ? json(n->val) : json(); }
json show(const TreeMathTestVector& v) {
  return { { "n_leaves", v.n_leaves.val }, { "n_nodes", v.n_nodes.val }, { "root", v.root.val },
           { "left", each(v.left, node) }, { "right", each(v.right, node) }, { "parent", each(v.parent, node) },
           { "sibling", each(v.sibling, node) } };
}
json show(const CryptoBasicsTestVector& w) {
  json j = { { "cipher_suite", int(w.cipher_suite.cipher_suite()) } };
  { auto& v = w.ref_hash; j["ref_hash"] = { N(label), H(value), H(out) }; }
  { auto& v = w.expand_with_label; j["expand_with_label"] = { H(secret), N(label), H(context), N(length), H(out) }; }
  { auto& v = w.derive_secret; j["derive_secret"] = { H(secret), N(label), H(out) }; }
  { auto& v = w.derive_tree_secret; j["derive_tree_secret"] = { H(secret), N(label), N(generation), N(length), H(out) }; }
  { auto& v = w.sign_with_label; j["sign_with_label"] = { K(priv), K(pub), H(content), N(label), H(signature) }; }
  { auto& v = w.encrypt_with_label;
    j["encrypt_with_label"] = { K(priv), K(pub), N(label), H(context), H(plaintext), H(kem_output), H(ciphertext) }; }
  return j;
}
json show(const SecretTreeTestVector& v) {
  auto step = [](auto& v) -> json {
    return { N(generation), H(handshake_key), H(handshake_nonce), H(application_key), H(application_nonce) }; };
  auto data = [](auto& v) -> json { return { H(sender_data_secret), H(ciphertext), H(key), H(nonce) }; };
  return { SUITE, { "sender_data", data(v.sender_data) }, H(encryption_secret),
           { "leaves", each(v.leaves, [&](auto& l) { return each(l, step); }) } };
}
json show(const KeyScheduleTestVector& v) {
  auto exporter = [](auto& v) -> json { return { N(label), H(context), N(length), H(secret) }; };
  auto epoch = [&](auto& v) -> json {
    return { H(tree_hash), H(commit_secret), H(psk_secret), H(confirmed_transcript_hash), H(group_context),
             H(joiner_secret), H(welcome_secret), H(init_secret), H(sender_data_secret), H(encryption_secret),
             H(exporter_secret), H(epoch_authenticator), H(external_secret), H(confirmation_key), H(membership_key),
             H(resumption_psk), K(external_pub), { "exporter", exporter(v.exporter) } }; };
  return { SUITE, H(group_id), H(initial_init_secret), { "epochs", each(v.epochs, epoch) } };
}
json show(const MessageProtectionTestVector& v) {
  return { SUITE, H(group_id), N(epoch), H(tree_hash), H(confirmed_transcript_hash), K(signature_priv),
           K(signature_pub), H(encryption_secret), H(sender_data_secret), H(membership_key), T(proposal),
           T(proposal_pub), T(proposal_priv), T(commit), T(commit_pub), T(commit_priv), H(application),
           T(application_priv) };
}
json show(const PSKSecretTestVector& v) {
  return { SUITE, { "psks", each(v.psks, [](auto& v) -> json { return { H(psk_id), H(psk), H(psk_nonce) }; }) },
           H(psk_secret) };
}
json show(const TranscriptTestVector& v) {
  return { SUITE, H(confirmation_key), T(authenticated_content), H(interim_transcript_hash_before),
           H(confirmed_transcript_hash_after), H(interim_transcript_hash_after) };
}
json show(const WelcomeTestVector& v) { return { SUITE, K(init_priv), K(signer_pub), T(key_package), T(welcome) }; }
json show(const TreeHashTestVector& v) {
  return { SUITE, H(group_id), T(tree), { "tree_hashes", each(v.tree_hashes, hex) },
           { "resolutions", each(v.resolutions, [](auto& r) { return each(r, node); }) } };
}
json show(const TreeOperationsTestVector& v) {
  return { SUITE, T(tree_before), H(tree_hash_before), T(proposal), { "proposal_sender", v.proposal_sender.val },
           T(tree_after), H(tree_hash_after) };
}
json show(const TreeKEMTestVector& v) {
  auto secret = [](auto& v) -> json { return { { "node", v.node.val }, H(path_secret) }; };
  auto leaf = [&](auto& v) -> json {
    return { { "index", v.index.val }, K(encryption_priv), K(signature_priv),
             { "path_secrets", each(v.path_secrets, secret) } }; };
  auto path = [](auto& v) -> json {
    return { { "sender", v.sender.val }, T(update_path), H(commit_secret), H(tree_hash_after),
             { "path_secrets", each(v.path_secrets, [](auto& s) { return s ? hex(*s) : json(); }) } }; };
  return { SUITE, H(group_id), N(epoch), H(confirmed_transcript_hash), T(ratchet_tree),
           { "leaves_private", each(v.leaves_private, leaf) }, { "update_paths", each(v.update_paths, path) } };
}
json show(const MessagesTestVector& v) {
  return { H(mls_welcome), H(mls_group_info), H(mls_key_package), H(ratchet_tree), H(group_secrets), H(add_proposal),
           H(update_proposal), H(remove_proposal), H(pre_shared_key_proposal), H(re_init_proposal),
           H(external_init_proposal), H(commit), H(public_message_proposal),
           H(public_message_commit), H(private_message) };
}

struct Client {
  HPKEPrivateKey init, leaf;
  SignaturePrivateKey sig;
  KeyPackage kp;
  explicit Client(CipherSuite s)
    : init(HPKEPrivateKey::generate(s)), leaf(HPKEPrivateKey::generate(s)), sig(SignaturePrivateKey::generate(s)) {
    ExtensionList extensions;
    extensions.add(ApplicationIDExtension{ random_bytes(2) });
    Capabilities c{ { ProtocolVersion::mls10 }, { s.cipher_suite() }, { 0xff00 }, {}, { CredentialType::basic } };
    LeafNode node(s, leaf.public_key, sig.public_key, Credential::basic(random_bytes(3)), c, Lifetime::create_default(),
                  extensions, sig);
    kp = KeyPackage(s, init.public_key, node, {}, sig);
  }
};

// A group goes through random operations, and the client that joins in epoch "before" watches the others.
json history(CipherSuite s, unsigned seed, int before, int after, size_t most) {
  std::mt19937 rng(seed);
  auto coin = [&](int n) { return rng() % n == 0; };
  auto outsider = SignaturePrivateKey::generate(s);
  auto extensions = [&] {
    ExtensionList e;
    e.add(ExternalSendersExtension{ { { SignaturePrivateKey::generate(s).public_key, Credential::basic({ 1 }) },
                                      { outsider.public_key, Credential::basic({ 2 }) } } });
    if (coin(2)) e.add(0xff00, random_bytes(4));
    return e;
  };
  std::map<bytes, bytes> psks{ { { 1 }, random_bytes(20) }, { { 2, 2 }, random_bytes(40) } };
  Client creator(s), watcher(s);
  auto id = random_bytes(8);
  std::map<uint32_t, State> members{ { 0, State(id, s, creator.leaf, creator.sig, creator.kp.leaf_node, extensions()) } };
  for (auto& [k, p] : psks) members.at(0).add_external_psk(k, p);
  json out = { { "cipher_suite", int(s.cipher_suite()) }, { "key_package", tls_hex(MLSMessage(watcher.kp)) },
               { "signature_priv", hex(watcher.sig.data) }, { "encryption_priv", hex(watcher.leaf.data) },
               { "init_priv", hex(watcher.init.data) }, { "epochs", json::array() },
               { "external_psks", each(psks, [](auto& p) -> json {
                   return { { "psk_id", hex(p.first) }, { "psk", hex(p.second) } }; }) } };
  std::optional<uint32_t> watching;
  bool steady = false; // all members were in the group in the epoch before
  for (int e = 0; e <= before + after; e++) {
    std::vector<uint32_t> active;
    for (auto& [k, _] : members) if (k != watching) active.push_back(k);
    std::shuffle(active.begin(), active.end(), rng);
    auto committer = active.back();
    active.pop_back();
    auto epoch = members.at(committer).epoch();
    auto opts = [&] { return MessageOpts{ coin(2), random_bytes(rng() % 3), rng() % 5 }; };
    std::vector<MLSMessage> proposals;
    std::vector<Proposal> inlined;
    std::vector<Client> joining;
    std::set<uint32_t> leaving;
    MLSMessage commit;
    std::optional<State> next;
    std::optional<Welcome> welcome;
    bool inline_tree = coin(2), external = e != before && e > 0 && coin(6) && members.size() < most;
    if (external) {
      Client c(s);
      std::optional<LeafIndex> prior;
      if (!active.empty() && coin(2)) { prior = LeafIndex(active.back()); leaving.insert(active.back()); }
      auto& from = members.at(committer);
      auto [m, state] = State::external_join(random_bytes(s.secret_size()), c.sig, c.kp, from.group_info(inline_tree),
        inline_tree ? std::nullopt : std::optional(from.tree()), { false, {}, 0 }, prior,
        coin(2) ? psks : std::map<bytes, bytes>());
      commit = m;
      for (auto& [k, p] : psks) state.add_external_psk(k, p);
      next = state;
    } else {
      auto& me = members.at(committer);
      auto any = [&]() -> State& { return active.empty() || coin(3) ? me : members.at(active[rng() % active.size()]); };
      if (e == before) { joining.push_back(watcher); inlined.push_back(me.add_proposal(watcher.kp)); }
      for (int n = rng() % 3; n > 0 && members.size() + joining.size() < most; n--) {
        joining.emplace_back(s);
        auto& c = joining.back();
        switch (rng() % 4) {
          case 0: inlined.push_back(me.add_proposal(c.kp)); break;
          case 1: proposals.push_back(any().add(c.kp, opts())); break;
          case 2: proposals.push_back(State::new_member_add(id, epoch, c.kp, c.sig)); break;
          default: proposals.push_back(external_proposal(s, id, epoch, me.add_proposal(c.kp), 1, outsider));
        }
      }
      if (coin(4)) inlined.push_back(me.pre_shared_key_proposal(bytes{ 1 }));
      if (coin(4)) proposals.push_back(any().pre_shared_key(bytes{ 2, 2 }, opts()));
      if (coin(3) && joining.empty() && steady) inlined.push_back(me.pre_shared_key_proposal(id, epoch - 1));
      if (coin(6)) proposals.push_back(any().group_context_extensions(extensions(), opts()));
      while (!active.empty() && coin(3)) {
        auto k = active.back();
        active.pop_back();
        if (coin(2)) { proposals.push_back(members.at(k).update(HPKEPrivateKey::generate(s), {}, opts())); continue; }
        leaving.insert(k);
        switch (rng() % 3) {
          case 0: inlined.push_back(me.remove_proposal(LeafIndex(k))); break;
          case 1: proposals.push_back(any().remove(LeafIndex(k), opts())); break;
          default: proposals.push_back(external_proposal(s, id, epoch, me.remove_proposal(LeafIndex(k)), 1, outsider));
        }
      }
      for (auto& p : proposals) for (auto& [k, state] : members) {
        try { state.handle(p); } catch (const std::exception&) {} // a member cannot decrypt what it has sent
      }
      auto [m, w, state] = me.commit(random_bytes(s.secret_size()), CommitOpts{ inlined, inline_tree, coin(3), {} }, opts());
      commit = m; welcome = w; next = state;
    }
    std::map<uint32_t, State> now;
    for (auto& [k, state] : members) {
      if (leaving.count(k)) continue;
      now.emplace(k, k == committer && !external ? *next : *state.handle(commit));
    }
    if (external) now.emplace(next->index().val, *next);
    for (auto& c : joining) {
      State state(c.init, c.leaf, c.sig, c.kp, *welcome, inline_tree ? std::nullopt : std::optional(next->tree()), psks);
      if (c.kp == watcher.kp) {
        watching = state.index().val;
        out["welcome"] = tls_hex(MLSMessage(*welcome));
        out["ratchet_tree"] = inline_tree ? json() : tls_hex(next->tree());
        out["initial_epoch_authenticator"] = hex(state.epoch_authenticator());
      }
      now.emplace(state.index().val, state);
    }
    members = now;
    steady = joining.empty() && !external;
    if (e > before) out["epochs"].push_back({ { "proposals", each(proposals, tls_hex<MLSMessage>) },
      { "commit", tls_hex(commit) }, { "epoch_authenticator", hex(next->epoch_authenticator()) } });
  }
  return out;
}

int verify() {
  json in;
  std::cin >> in;
  auto b = [](const json& x) { return from_hex(x.get<std::string>()); };
  for (auto& j : in) {
    PassiveClientTestVector v;
    CipherSuite s = v.cipher_suite = CipherSuite::ID(j["cipher_suite"].get<int>());
    v.key_package = tls::get<MLSMessage>(b(j["key_package"]));
    v.signature_priv = SignaturePrivateKey::parse(s, b(j["signature_priv"]));
    v.encryption_priv = HPKEPrivateKey::parse(s, b(j["encryption_priv"]));
    v.init_priv = HPKEPrivateKey::parse(s, b(j["init_priv"]));
    for (auto& p : j["external_psks"]) v.external_psks.push_back({ b(p["psk_id"]), b(p["psk"]) });
    try {
      v.welcome = tls::get<MLSMessage>(b(j["welcome"]));
      if (!j["ratchet_tree"].is_null()) v.ratchet_tree = tls::get<TreeKEMPublicKey>(b(j["ratchet_tree"]));
      v.initial_epoch_authenticator = b(j["initial_epoch_authenticator"]);
      for (auto& e : j["epochs"]) {
        v.epochs.push_back({ {}, tls::get<MLSMessage>(b(e["commit"])), b(e["epoch_authenticator"]) });
        for (auto& p : e["proposals"]) v.epochs.back().proposals.push_back(tls::get<MLSMessage>(b(p)));
      }
      std::cout << v.verify().value_or("accepted") << "\n";
    } catch (const std::exception& x) { std::cout << "refused: " << x.what() << "\n"; }
  }
  return 0;
}

int main(int, char** argv) {
  std::string kind = argv[1];
  if (kind == "verify") return verify();
  auto out = json::array();
  if (kind == "tree-math") for (uint32_t n = 1; n <= 64; n *= 2) out.push_back(show(TreeMathTestVector(n)));
  if (kind == "messages") out.push_back(show(MessagesTestVector()));
  for (int id = 1; id <= 7; id++) {
    CipherSuite s = CipherSuite::ID(id);
    if (kind == "crypto-basics") out.push_back(show(CryptoBasicsTestVector(s)));
    if (kind == "secret-tree") for (uint32_t n : { 1, 8 }) out.push_back(show(SecretTreeTestVector(s, n, { 0, 1, 15 })));
    if (kind == "key-schedule") out.push_back(show(KeyScheduleTestVector(s, 3)));
    if (kind == "message-protection") out.push_back(show(MessageProtectionTestVector(s)));
    if (kind == "psk_secret") for (size_t n : { 0, 1, 3 }) out.push_back(show(PSKSecretTestVector(s, n)));
    if (kind == "transcript-hashes") out.push_back(show(TranscriptTestVector(s)));
    if (kind == "welcome") out.push_back(show(WelcomeTestVector(s)));
    int n = 0, step = id == 1 ? 1 : 5; // fewer cases for the other suites
    if (kind == "tree-validation")
      for (auto t : all_tree_structures) if (n++ % step == 0) out.push_back(show(TreeHashTestVector(s, t)));
    if (kind == "tree-operations")
      for (auto t : TreeOperationsTestVector::all_scenarios) out.push_back(show(TreeOperationsTestVector(s, t)));
    if (kind == "treekem") 
      for (auto t : treekem_test_tree_structures) if (++n % step == 0) out.push_back(show(TreeKEMTestVector(s, t)));
    if (kind == "passive-client") 
      for (int seed = 0; seed < 10; seed += step) out.push_back(history(s, 10 * id + seed, seed, 4 + seed, 9));
  }
  std::cout << out.dump() << "\n";
}
