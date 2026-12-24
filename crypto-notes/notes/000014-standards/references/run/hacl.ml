(* hacl FILE…: runs the lines of vector files whose operation HACL*'s specifications have. Extraction drops the
   preconditions, so "need" passes over the lines that lie outside them. An answer "_" is not compared. *)
open Spec_Hash_Definitions
module Seq = FStar_Seq_Base
let need c = if not c then raise Not_found
let size s = need (s.[0] = 'x'); (String.length s - 1) / 2
(* The extracted modules give bytes several types with one representation. *)
let bytes s = Obj.magic (Seq.seq_of_list (List.init (size s) (fun i -> int_of_string ("0x" ^ String.sub s (2 * i + 1) 2))))
let sized n s = need (size s = n); bytes s
let hex q = "x" ^ String.concat "" (List.map (Printf.sprintf "%02x") (Seq.seq_to_list (Obj.magic q)))
let part s i n = "x" ^ String.sub s (2 * i + 1) (2 * n)
let nat s = if s.[0] = 'x' then Z.of_string ("0" ^ s) else (need (s.[0] >= '0' && s.[0] <= '9'); Z.of_string s)
let len s = Z.of_int (size s)
let octets n x = need (Z.numbits x <= 8 * n); bytes ("x" ^ Z.format (Printf.sprintf "%%0%dx" (2 * n)) x)
let number q = Z.to_string (Z.of_string ("0" ^ hex q))
let option f = function Some x -> f x | None -> ["fail"]
let one q = [hex q]
let truth b = [if b then "1" else "0"]
let halves q = let h = hex q in let n = size h / 2 in [number (bytes (part h 0 n)); number (bytes (part h n n))]

let algs = ["SHA-1", SHA1; "SHA-224", SHA2_224; "SHA-256", SHA2_256; "SHA-384", SHA2_384; "SHA-512", SHA2_512;
  "SHA3-224", SHA3_224; "SHA3-256", SHA3_256; "SHA3-384", SHA3_384; "SHA3-512", SHA3_512]
(* The name of an operation, and the hash function or curve at its end. *)
let split op =
  let ends = List.map fst algs @ ["P-256"; "secp256k1"] in
  match List.find_opt (fun e -> String.ends_with ~suffix:("-" ^ e) op) ends with
  | Some e when not (List.mem op ends) -> String.sub op 0 (String.length op - String.length e - 1), e
  | _ -> op, ""
(* The first n bits of m, if they are whole bytes. *)
let message m n = let n = int_of_string n in need (n mod 8 = 0 && n <= 8 * size m); bytes (part m 0 (n / 8))
let aes v k b = Spec_AES.aes_encrypt_block v (Spec_AES.aes_key_expansion v (bytes k)) (sized 16 b)
let blake2 f most nn k m = need (Z.leq Z.one nn && Z.to_int nn <= most && size k <= most); one (f m (len k) (bytes k) nn)

let scalar x = octets 32 (nat x)
let point x y = Seq.append (scalar x) (scalar y)
let reversed q = Obj.magic (Seq.seq_of_list (List.rev (Seq.seq_to_list (Obj.magic q))))
let little q = number (reversed q)
let extended x y z = let ( * ) = Spec_Curve25519.op_Star_Percent and x, y, z = nat x, nat y, nat z in x * z, y * z, z, x * y * z
let affine p = let x, y = Spec_Ed25519_PointOps.to_aff_point p in [Z.to_string x; Z.to_string y]
let on curve p256 k256 = if curve = "P-256" then p256 else k256
let ecdh c q d = on c Spec_P256.ecdh Spec_K256.ecdh q (scalar d)
let decode c q = match size q with
  | 65 -> on c Spec_P256.pk_uncompressed_to_raw Spec_K256.pk_uncompressed_to_raw (bytes q)
  | 33 -> on c Spec_P256.pk_compressed_to_raw Spec_K256.pk_compressed_to_raw (bytes q)
  | _ -> raise Not_found
let ecdsa h = Spec_P256.Hash (List.assoc h ["SHA-256", SHA2_256; "SHA-384", SHA2_384; "SHA-512", SHA2_512])
let sign c h m d k = option halves (if c = "P-256" then Spec_P256.ecdsa_signature_agile (ecdsa h) (len m) (bytes m) (scalar d) (scalar k)
  else (need (h = "SHA-256"); Spec_K256.ecdsa_sign_sha256 (len m) (bytes m) (scalar d) (scalar k)))
let verify c h m r s q = truth (if c = "P-256" then Spec_P256.ecdsa_verification_agile (ecdsa h) (len m) (bytes m) q (scalar r) (scalar s)
  else (need (h = "SHA-256"); Spec_K256.ecdsa_verify_sha256 (len m) (bytes m) q (point r s)))
let numbered h = List.assoc h ["2", "SHA-256"; "3", "SHA-384"; "4", "SHA-512"]  (* in the operations of SEC 1 *)
let abscissa q = bytes (part (hex q) 0 32)

(* The groups of RFC 7919, numbered from first. *)
let group g first = List.assoc (int_of_string g - first) Spec_FFDHE.[0, FFDHE2048; 1, FFDHE3072; 2, FFDHE4096; 3, FFDHE6144; 4, FFDHE8192]
let padded a x = octets (Z.to_int (Spec_FFDHE.ffdhe_len a)) (nat x)
let ffdhe_public g x = let a = group g 5 in need (Z.gt (nat x) Z.one); Spec_FFDHE.ffdhe_secret_to_public a (padded a x)
let ffdhe g x y = let a = group g 5 in Spec_FFDHE.ffdhe_shared_secret a (padded a x) (padded a y)

(* RSASSA-PSS with one hash function throughout, on a modulus of more than one bit. *)
let pss name hash = let a = List.assoc hash algs in
  need (String.ends_with ~suffix:("-MGF1-" ^ hash) name && Spec_RSAPSS.hash_is_supported a); a
let fits a salt bits = Z.(salt + hash_length a + ~$2 <= cdiv bits ~$8)
let modulus n = let n = nat n in n, Z.of_int (Z.numbits n)

(* The commands of SP 800-90A's operation DRBG-HMAC, with one internal state. Four numbers among the results show
   that a command drew from the queue of entropy inputs. *)
let rec drbg a st queue commands want =
  let drew = match want with w :: _ -> List.mem w ["112"; "128"; "192"; "256"] | [] -> false in
  let after = List.filteri (fun i _ -> i > if drew then 4 else 0) want and log = if drew then ["_"; "_"; "_"; "_"] else [] in
  let draw () = need drew; bytes (List.hd queue) and left = List.filteri (fun i _ -> i > 0 || not drew) queue in
  match commands, st with
  | [], _ -> []
  | x :: rest, _ when x.[0] = 'x' -> drbg a st (queue @ [x]) rest want
  | "1" :: nonce :: _ :: _ :: x :: rest, None ->
    log @ "_" :: drbg a (Some (Spec_HMAC_DRBG.instantiate a (draw ()) (bytes nonce) (bytes x))) left rest after
  | "2" :: _ :: _ :: x :: rest, Some s -> log @ "_" :: drbg a (Some (Spec_HMAC_DRBG.reseed a s (draw ()) (bytes x))) left rest after
  | ("3" | "4" as c) :: _ :: n :: _ :: _ :: x :: rest, Some s ->
    let s, x = if drew then Spec_HMAC_DRBG.reseed a s (draw ()) (bytes x), "x" else s, x in
    need (int_of_string n mod 8 = 0 && n <> "0");
    let out, s = Option.get (Spec_HMAC_DRBG.generate a s (Z.of_int (int_of_string n / 8)) (bytes x)) in
    log @ (if c = "3" then hex out else "_") :: drbg a (Some s) left rest after
  | _ -> raise Not_found
let drbg_alg h = let a = List.assoc h algs in need (Spec_HMAC_DRBG.is_supported_alg a); a
let state (Spec_HMAC_DRBG.State (k, v, c)) = [hex v; hex k; Z.to_string c]

(* HPKE with the KEMs on P-256 and X25519. A message is sealed with ChaCha20-Poly1305 only, since the steps of AES
   under their GCM are assumed and not defined. *)
module Hpke = Spec_Agile_HPKE
let ( let* ) = Option.bind
let kdf id = List.assoc id ["1", SHA2_256; "2", SHA2_384; "3", SHA2_512]
let suite kem f aead : Hpke.ciphersuite = List.assoc kem Spec_Agile_DH.["16", DH_P256; "32", DH_Curve25519], SHA2_256,
  List.assoc aead Hpke.["1", Seal AES128_GCM; "2", Seal AES256_GCM; "3", Seal CHACHA20_POLY1305; "65535", ExportOnly], kdf f
let kem id = suite id "1" "3"
let secret k = if k.[0] = 'x' then sized 32 k else octets 32 (nat k)
let public c k = sized (Z.to_int (Hpke.size_dh_public c)) k
let plain c k = Hpke.deserialize_public_key c (public c k)
let ephemeral c ikm = Option.map fst (Hpke.derive_key_pair c (bytes ikm))
let context (k, n, seq, e) = [hex k; hex n; Z.to_string seq; hex e]
let setup_s c mode pk info psk id sk ikm = let* e = ephemeral c ikm in
  let pk, info = plain c pk, bytes info in need (mode = "0" || mode = "2" || psk <> "x" && id <> "x");
  match mode with
  | "0" -> Hpke.setupBaseS c e pk info | "1" -> Hpke.setupPSKS c e pk info (bytes psk) (bytes id)
  | "2" -> Hpke.setupAuthS c e pk info (secret sk) | _ -> Hpke.setupAuthPSKS c e pk info (bytes psk) (bytes id) (secret sk)
let setup_r c mode enc sk info psk id pk =
  let enc, sk, info = public c enc, secret sk, bytes info in need (mode = "0" || mode = "2" || psk <> "x" && id <> "x");
  match mode with
  | "0" -> Hpke.setupBaseR c enc sk info | "1" -> Hpke.setupPSKR c enc sk info (bytes psk) (bytes id)
  | "2" -> Hpke.setupAuthR c enc sk info (plain c pk) | _ -> Hpke.setupAuthPSKR c enc sk info (bytes psk) (bytes id) (plain c pk)
let rec in_turn f x = function
  | a :: b :: rest -> (match f x (bytes a) b with Some (x, y) -> hex y :: in_turn f x rest | None -> "fail" :: in_turn f x rest)
  | _ -> []
let sealing c x a p = Hpke.context_seal c x a (bytes p)
let opening c x a t = need (size t >= 16); Hpke.context_open c x a (bytes t)
let hpke op args served = match op, args with
  | "LabeledExtract", [f; id; salt; label; ikm] -> one (Hpke.labeled_extract (kdf f) (bytes id) (bytes salt) (bytes label) (bytes ikm))
  | "LabeledExpand", [f; id; prk; label; info; l] when served ->
    one (Hpke.labeled_expand (kdf f) (bytes id) (bytes prk) (bytes label) (bytes info) (nat l))
  | "DeriveKeyPair", [k; ikm] ->
    option (fun (sk, pk) -> [if k = "16" then number sk else hex sk; hex pk]) (Hpke.derive_key_pair (kem k) (bytes ikm))
  | "Encap", [k; pk; ikm] -> let c = kem k in
    option (fun (z, enc) -> [hex z; hex enc]) (let* e = ephemeral c ikm in Hpke.encap c e (plain c pk))
  | "AuthEncap", [k; pk; sk; ikm] -> let c = kem k in
    option (fun (z, enc) -> [hex z; hex enc]) (let* e = ephemeral c ikm in Hpke.auth_encap c e (plain c pk) (secret sk))
  | "Decap", [k; enc; sk] -> let c = kem k in option one (Hpke.decap c (public c enc) (secret sk))
  | "AuthDecap", [k; enc; sk; pk] -> let c = kem k in option one (Hpke.auth_decap c (public c enc) (secret sk) (plain c pk))
  | _, k :: f :: a :: args -> let c = suite k f a in (match op, args with
    | "KeySchedule", [mode; z; info; psk; id] when served ->
      context (Hpke.key_schedule c (List.assoc mode Hpke.["0", Base; "1", PSK; "2", Auth; "3", AuthPSK]) (bytes z) (bytes info)
        (if psk = "x" then None else Some (bytes psk, bytes id)))
    | "SetupS", [m; pk; info; psk; id; sk; r] -> option (fun (enc, x) -> hex enc :: context x) (setup_s c m pk info psk id sk r)
    | "SetupR", [m; enc; sk; info; psk; id; pk] -> option context (setup_r c m enc sk info psk id pk)
    | "Export", [key; n; seq; e; x; l] when served -> one (Hpke.context_export c (bytes key, bytes n, nat seq, bytes e) (bytes x) (nat l))
    | "SendExport", [m; pk; info; psk; id; sk; r; x; l] when served ->
      option (fun (enc, y) -> [hex enc; hex (Hpke.context_export c y (bytes x) (nat l))]) (setup_s c m pk info psk id sk r)
    | "ReceiveExport", [m; enc; sk; info; psk; id; pk; x; l] when served ->
      option (fun y -> one (Hpke.context_export c y (bytes x) (nat l))) (setup_r c m enc sk info psk id pk)
    | "ContextS.Seal", key :: n :: seq :: e :: rest when a = "3" -> in_turn (sealing c) (bytes key, bytes n, nat seq, bytes e) rest
    | "ContextR.Open", key :: n :: seq :: e :: rest when a = "3" -> in_turn (opening c) (bytes key, bytes n, nat seq, bytes e) rest
    | "Seal", [m; pk; info; psk; id; sk; r; aad; pt] when a = "3" ->
      option (fun (enc, x) -> hex enc :: in_turn (sealing c) x [aad; pt]) (setup_s c m pk info psk id sk r)
    | ("Open" | "Opens"), m :: enc :: sk :: info :: psk :: id :: pk :: rest when a = "3" ->
      option (fun x -> in_turn (opening c) x rest) (setup_r c m enc sk info psk id pk)
    | _ -> raise Not_found)
  | _ -> raise Not_found

let rec run op args want = let name, last = split op in
  let alg () = List.assoc last algs and served = want <> ["fail"] in
  match name, args with
  | _, [m; n] when List.mem_assoc op algs -> one (Spec_Agile_Hash.hash (List.assoc op algs) (message m n))
  | ("SHAKE128" | "SHAKE256"), [m; n; d] when int_of_string d mod 8 = 0 ->
    let m = message m n in
    one ((if op = "SHAKE128" then Spec_SHA3.shake128 else Spec_SHA3.shake256) (Seq.length m) m (Z.of_int (int_of_string d / 8)))
  | "BLAKE2b", [nn; k; m] -> blake2 Spec_Blake2.blake2b 64 (nat nn) k (bytes m)
  | "BLAKE2s", [nn; k; m] -> blake2 Spec_Blake2.blake2s 32 (nat nn) k (bytes m)
  | "HMAC", [k; m] -> one (Spec_Agile_HMAC.hmac (alg ()) (bytes k) (bytes m))
  | "MAC", [k; n; m; l; t] when served ->
    [hex (message (hex (Spec_Agile_HMAC.hmac (alg ()) (message k n) (message m l))) t)]
  | "HKDF-Extract", [s; k] -> one (Spec_Agile_HKDF.extract (alg ()) (bytes s) (bytes k))
  | "HKDF-Expand", [k; i; l] when served -> one (Spec_Agile_HKDF.expand (alg ()) (bytes k) (bytes i) (nat l))
  | "HKDF", [s; k; i; l] when served && l.[0] <> 'x' ->
    one Spec_Agile_HKDF.(expand (alg ()) (extract (alg ()) (bytes s) (bytes k)) (bytes i) (nat l))
  | ("CTR-Encryption" | "CTR-Decryption"), [k; "128"; t; x] when size k <> 24 && served ->
    one (Spec_AES.aes_ctr_encrypt_bytes (if size k = 16 then AES128 else AES256) (bytes k) (len t) (sized 16 t) Z.zero (bytes x))
  | "AES-128", [k; b] -> one (aes AES128 k b)
  | "AES-256", [k; b] -> one (aes AES256 k b)
  | "aead-encrypt", ["29"; k; n; p; a] when served -> one (Spec_Chacha20Poly1305.aead_encrypt (bytes k) (sized 12 n) (bytes p) (bytes a))
  | "aead-decrypt", ["29"; k; n; a; c] when size c >= 16 -> let l = size c - 16 in
    option one (Spec_Chacha20Poly1305.aead_decrypt (bytes k) (sized 12 n) (bytes (part c 0 l)) (bytes (part c l 16)) (bytes a))
  | "chacha20", [k; i; n; m] when served -> one (Spec_Chacha20.chacha20_encrypt_bytes (bytes k) (bytes n) (nat i) (bytes m))
  | "poly1305", [k; m] -> one (Spec_Poly1305.poly1305_mac (bytes m) (bytes k))
  | "HMAC-update", [x; k; v] -> let k, v = Spec_HMAC_DRBG.update (drbg_alg last) (bytes x) (bytes k) (bytes v) in [hex k; hex v]
  | "HMAC-instantiate", [e; n; p] -> state (Spec_HMAC_DRBG.instantiate (drbg_alg last) (bytes e) (bytes n) (bytes p))
  | "HMAC-reseed", [v; k; c; e; x] ->
    state (Spec_HMAC_DRBG.reseed (drbg_alg last) (State (bytes k, bytes v, nat c)) (bytes e) (bytes x))
  | "DRBG-HMAC", _ when served && not (List.mem "-1" want || List.mem "-2" want) ->
    drbg (drbg_alg last) None [] (List.filteri (fun i _ -> i > 8) args) want
  | "X25519", [k; u] -> one (Spec_Curve25519.scalarmult (bytes k) (bytes u))
  | "X25519-public", [k] -> one (Spec_Curve25519.secret_to_public (bytes k))
  | "Ed25519-public", [k] -> let a = hex (Spec_Ed25519.secret_to_public (bytes k)) in [a; "_"; a]
  | "Ed25519-keyPair", [k] -> ["_"; hex (Spec_Ed25519.secret_to_public (bytes k))]
  | "Ed25519-sign", (["0"; "x"; k; m] | [m; k; _; "x"]) -> one (Spec_Ed25519.sign (sized 32 k) (bytes m))
  | "Ed25519-verify", ["0"; "x"; a; m; s] when List.length want = 2 -> (* where the two equations agree *)
    need (List.hd want = List.nth want 1);
    let v = if Spec_Ed25519.verify (sized 32 a) (bytes m) (sized 64 s) then "1" else "fail" in [v; v]
  | "6-verify", [a; m; s] -> (* but for the string that only section 6 decodes *)
    let extra = "xec" ^ String.make 62 'f' in need (size s = 64 && a <> extra && part s 0 32 <> extra);
    [if Spec_Ed25519.verify (sized 32 a) (bytes m) (bytes s) then "1" else "fail"]
  | "Ed25519-scalar", [k] -> [little (fst (Spec_Ed25519.secret_expand (sized 32 k)))]
  | "Ed25519-decode", [s] -> option affine (Spec_Ed25519_PointOps.point_decompress (sized 32 s))
  | "Ed25519-encode", [x; y] -> one (Spec_Ed25519_PointOps.point_compress (extended x y "1"))
  | "Ed25519-mul", [k; x; y] -> affine (Spec_Ed25519.point_mul (reversed (scalar k)) (extended x y "1"))
  | "Ed25519-formulas", [x; y; z; x'; y'; z'] -> let p = extended x y z and q = extended x' y' z' in
    Spec_Ed25519_PointOps.(affine (point_add p q) @ ["_"] @ affine (point_double q) @ ["_"])
  | "Ed25519-verify", ["0"; m; s; a; "x"] -> truth (Spec_Ed25519.verify (sized 32 a) (bytes m) (sized 64 s))
  | "public", [d] when served && Z.lt (nat d) (on last Spec_P256_PointOps.order Spec_K256_PointOps.q) ->
    option halves (on last Spec_P256.secret_to_public Spec_K256.secret_to_public (scalar d))
  | "curve", [] -> let p, n, (x, y, _) = on last Spec_P256_PointOps.(prime, order, base_point) Spec_K256_PointOps.(prime, q, g) in
    List.map Z.to_string [p] @ ["_"; Z.to_string n; "_"; "_"; "_"; Z.to_string x; Z.to_string y]
  | "keypair", [d] -> d :: run ("public-" ^ last) [d] want
  | "validate", [x; y] when last <> "" && served -> let v = run ("valid-" ^ last) [x; y] want in v @ v
  | "valid", [x; y] -> truth (on last Spec_P256.validate_public_key Spec_K256.validate_public_key (point x y))
  | "encode", [x; y] -> let q = point x y in
    on last Spec_P256.[hex (pk_compressed_from_raw q); hex (pk_uncompressed_from_raw q)]
      Spec_K256.[hex (pk_compressed_from_raw q); hex (pk_uncompressed_from_raw q)]
  | "decode", [q] when size q = 33 -> option (fun q -> "1" :: halves q) (decode last q)
  | "dh", [d; x; y] -> let z = option (fun z -> [number (abscissa z)]) (ecdh last (point x y) d) in z @ z (* cofactor 1 *)
  | "cdh", [d; x; y] -> option (fun z -> one (abscissa z)) (ecdh last (point x y) d)
  | "dh-encoded", [d; q] -> option (fun z -> one (abscissa z)) (Option.bind (decode last q) (fun q -> ecdh last q d))
  | "CDH", [d; x; y] -> option (fun z -> one (abscissa z)) (ecdh last (point x y) d)
  | "encoded", [_; d; q; "0"; "256"; "0"] -> run ("dh-encoded-" ^ last) [d; q] want
  | "sign", [h; d; m; "0"; k] -> sign last (numbered h) m d k
  | ("verify" | "verify-key"), [h; x; y; m; r; s] -> verify last (numbered h) m r s (point x y)
  | _, [m; d; "1"; k] when fst (split name) = "ECDSA-sign" -> sign last (snd (split name)) m d k
  | _, [m; r; s; x; y] when fst (split name) = "ECDSA-verify" -> verify last (snd (split name)) m r s (point x y)
  | "plain-P-256", [d; m; k] -> sign "P-256" last m d k
  | "sign-P-256", [d; m] -> "_" :: sign "P-256" last m d (List.hd want)
  | "group", [g] when served -> let Mk_ffdhe_params (_, p, _, g) = Spec_FFDHE.get_ffdhe_params (group g 256) in ["_"; number p; number g; "_"]
  | "ffc-key", ["b"; g; x; y] when want = ["1"] -> truth (number (ffdhe_public g x) = Z.to_string (nat y))
  | ("ffc-extra" | "ffc-testing"), "b" :: g :: _ when served -> ["_"; number (ffdhe_public g (List.hd want))]
  | "ffc-dhEphem", ["b"; g; "1"; x; _; y; "0"; _; "0"] -> option one (ffdhe g x y)
  | "ffc-dhEphem", ["b"; g; _; x; _; y; "0"; _; "1"; z] when want = ["1"] -> truth (Option.map hex (ffdhe g x y) = Some z)
  | ("PSS-sign" | "PSS-verify"), "0" :: args when served && List.length want = 1 ->
    need (Z.leq (nat (List.hd args)) (hash_length (alg ())));  (* FIPS 186-5 refuses longer salts *)
    run (Printf.sprintf "RSASSA-%s-MGF1-%s-%s" (String.uppercase_ascii name) last last) args want
  | "MGF1", [x; n] when n <> "0" -> need (Spec_RSAPSS.hash_is_supported (alg ())); one (Spec_RSAPSS.mgf_hash (alg ()) (len x) (bytes x) (nat n))
  | _, [l; m; bits; salt] when String.starts_with ~prefix:"EMSA-PSS-ENCODE" op ->
    let a = pss name last in need (fits a (nat l) (nat bits));
    one (Spec_RSAPSS.pss_encode a (nat l) (bytes salt) (len m) (bytes m) (nat bits))
  | _, [l; m; bits; em] when String.starts_with ~prefix:"EMSA-PSS-VERIFY" op ->
    let a = pss name last in need (fits a (nat l) (nat bits));
    truth (Spec_RSAPSS.pss_verify a (nat l) (len m) (bytes m) (nat bits) (bytes em))
  | _, [l; m; salt; n; d] when String.starts_with ~prefix:"RSASSA-PSS-SIGN" op && served ->
    (* Their signing checks the result with e, which the line does not give. *)
    let n, bits = modulus n and d = nat d in
    let e = List.find Z.(fun e -> powm ~$2 (e * d) n = ~$2) Z.[~$3; ~$17; ~$65537] in
    option one (Spec_RSAPSS.rsapss_sign (pss name last) bits (Mk_rsapss_skey (Mk_rsapss_pkey (n, e), d))
      (nat l) (bytes salt) (len m) (bytes m))
  | _, [l; m; s; n; e] when String.starts_with ~prefix:"RSASSA-PSS-VERIFY" op ->
    let n, bits = modulus n in
    truth (Spec_RSAPSS.rsapss_verify (pss name last) bits (Mk_rsapss_pkey (n, nat e)) (nat l) (len s) (bytes s) (len m) (bytes m))
  | _ -> hpke op args served

let rec same got want = match got, want with
  | [], [] -> true
  | g :: got, w :: want -> (g = "_" || g = w) && same got want
  | _ -> false
let rec cut = function "=>" :: want -> [], want | a :: rest -> let args, want = cut rest in a :: args, want | [] -> raise Not_found

let () =
  let count = Hashtbl.create 99 and bad = ref 0 in
  List.iter (fun file -> In_channel.with_open_text file In_channel.input_lines |> List.iteri (fun i line ->
    try
      let op :: rest = List.filter ((<>) "") (String.split_on_char ' ' line) in
      let args, want = cut (List.map String.lowercase_ascii rest) in
      let got = run op args want in
      Hashtbl.replace count op (1 + Option.value ~default:0 (Hashtbl.find_opt count op));
      if not (same got want) then (incr bad;
        let got = String.concat " " got in
        Printf.printf "%s:%d: %s gives %s\n" file (i + 1) op (String.sub got 0 (min 24 (String.length got))))
    with Not_found | Match_failure _ -> ())) (List.tl (Array.to_list Sys.argv));
  Hashtbl.to_seq count |> List.of_seq |> List.sort compare |> List.iter (fun (op, n) -> Printf.printf "%s %d\n" op n);
  Printf.printf "%d the same, %d differ\n" (Hashtbl.fold (fun _ -> (+)) count 0 - !bad) !bad; exit (min !bad 1)
