import Theorems.Sp800208Second.Tables

/-! # SP 800-208: the two texts agree on the algorithms for XMSS and XMSS^MT -/
namespace Standards.Sp800208Second.Agree
open Rfc8391 hiding XMSS XMSSMT PrivateKey XMSS_keyGen getIdx
open Rfc8391.XMSSMT (h d d_range)
attribute [local instance] xmssmt

/-! ## 7.2: XMSS^MT -/

section
variable [s : Setting]
open Sp800208 (XMSS'_keyGen XMSS'_sign)

theorem shape_h : shape.h = h := d_range.2.2

theorem address (P : Place shape) : Sp800208.address P.L P.t = P.start := by
  simp [Sp800208.address, Place.start, BitVec.ofNatLT_eq_ofNat]

omit s in
theorem sk {S : Shape} (T : Tree S) (i : Fin (2 ^ S.k)) (j) :
    @Sp800208.sk (family S.f) _ _ T.S_XMSS T.SEED T.place.start i j = T.sk i j := by
  simp only [Sp800208.sk, Tree.sk, Place.address_eq, word, BitVec.ofNatLT_eq_ofNat]
  congr 3

theorem wots_sk (P : Place shape) (S SEED) :
    Sp800208.wots_sk S SEED P.start = fun i : Fin (2 ^ (h / d)) => Tree.wots_sk ⟨P, S, SEED⟩ i :=
  funext fun i => congrArg Vector.ofFn (funext (sk ⟨P, S, SEED⟩ i))

/-- Algorithm 10': the private key of a module at the place `P`. -/
def key (P : Place shape) (K : Module shape) : Sp800208.PrivateKey P.L := ⟨K.rfc (P.t * 2 ^ shape.k + K.spent), P.t⟩

theorem root (P : Place shape) (S SEED idx R r hs e) :
    (treeHash (h := h / d) ⟨idx, (Tree.wots_sk ⟨P, S, SEED⟩ ·), R, r, SEED⟩ 0 (h / d) P.start hs).get e =
      (Tree.public ⟨P, S, SEED⟩).root :=
  (get_treeHash_root ..).trans (Module.node_eq ⟨⟨P, S, SEED⟩, R, r, 0⟩ idx ..).symm

theorem parts (PK : Public shape) : getRoot PK.bytes = PK.root ∧ getSEED PK.bytes = PK.SEED := parts_key ..

theorem keyGen_top (S_XMSS SK_PRF SEED : shape.f.Draw) (PK_MT) :
    (keyGen S_XMSS SK_PRF (.top SEED)).toOption.map (fun K => (key (.top _) K, K.public.bytes)) =
      XMSS'_keyGen (Place.top shape).L (Place.top shape).t PK_MT S_XMSS.output (fun _ => SEED.output)
        SK_PRF.output := by
  simp only [XMSS'_keyGen, address, dif_yes (show (Place.top shape).L.val = d - 1 from rfl)]
  obtain ⟨_, _, _ | S⟩ := S_XMSS; · rfl
  obtain ⟨_, _, _ | SEED⟩ := SEED; · rfl
  obtain ⟨_, _, _ | R⟩ := SK_PRF; · rfl
  simp only [Option.bind_eq_bind, Option.bind_some, wots_sk, root]; rfl

theorem keyGen_below (S_XMSS SK_PRF : shape.f.Draw) (P h PK_MT SEED) :
    (keyGen S_XMSS SK_PRF (.below P h PK_MT)).toOption.map (fun K => (key P K, K.public.bytes)) =
      XMSS'_keyGen P.L P.t (fun _ => PK_MT.bytes) S_XMSS.output SEED SK_PRF.output := by
  simp only [XMSS'_keyGen, address, dif_no (show ¬P.L.val = d - 1 from h), parts]
  obtain ⟨_, _, _ | S⟩ := S_XMSS; · rfl
  obtain ⟨_, _, _ | R⟩ := SK_PRF; · rfl
  simp only [Option.bind_eq_bind, Option.bind_some, wots_sk, root]; rfl

/-- Algorithm 12': a signature as a string of fixed length. -/
def string (Sig : Signature shape) : Sp800208.Signature :=
  toByte Sig.idx (ceilDiv h 8) (Nat.lt_of_lt_of_le Sig.idx.isLt
    (Nat.pow_le_pow_right (by omega) (by rw [shape_h]; unfold ceilDiv; omega))) ++
    Sig.r ++ (Sig.ots ++ Sig.auth).flatten

theorem string_eq (Sig : Signature shape) (h) : (string Sig).toList = Sig.bytes (ceilDiv shape.h 8) h := by
  simp only [string, Signature.bytes, Signature.reduced, Vector.toList_append]
  congr <;> simp [shape_h]

theorem getIdx_string (Sig : Signature shape) :
    Sp800208.getIdx (string Sig) = Sig.idx ∧ (Sp800208.getSig (string Sig)).toList = Sig.reduced := by
  exact ⟨(congrArg (toInt · |>.toNat) (part_three ..).1).trans (congrArg BitVec.toNat (toInt_toByte ..)),
    congrArg _ (part_three ..).2.2⟩

omit s in
theorem zero (n h) : Vector.replicate n 0 = toByte 0 n h := by ext; simp [toByte, bytesBE, bytesLE]

/-- Algorithm 12': the second text signs if the preconditions of the first hold, with the same result. -/
theorem sign (K : Module shape) (M hM hi) :
    (K.sign M).toOption.map (fun x => (key K.place x.2, string x.1)) = XMSS'_sign M (key K.place K) hM hi := by
  have lt : K.spent.val < 2 ^ shape.k := by simpa [key, Module.rfc, Nat.succ_mul] using hi.2
  have tree (M') (e) := (K.treeSig_eq (K.place.t * 2 ^ shape.k + K.spent + 1) ⟨K.spent, lt⟩ M').symm.trans
    (congrArg (treeSig M' _ · _) (Fin.ext (b := ⟨_, e⟩) (Nat.add_sub_cancel_left (K.place.t * 2 ^ shape.k) _).symm))
  rw [← address] at tree
  rw [Module.sign, dif_yes lt, XMSS'_sign]
  simp only [Module.digest]
  by_cases hL : K.place.L.val > 0
  · simp only [hL, ↓reduceIte, ↓reduceDIte, dif_yes (show M.length = shape.f.n from hM.1 hL)]
    exact congrArg₂ (fun r x => some (_, _ ++ r ++ x)) (zero ..) (tree ..)
  · simp only [hL, ↓reduceIte, ↓reduceDIte, dif_yes (show shape.f.Takes _ from hM.2 hL)]
    exact congrArg (fun x => some (_, _ ++ x)) (tree ..)

/-- Algorithm 12': it refuses otherwise. -/
theorem sign_refuses (K : Module shape) (M) {x} (e : K.sign M = .ok x) :
    ((K.place.L.val > 0 → M.length = n) ∧ (¬K.place.L.val > 0 → fits M.length)) ∧ (key K.place K).Usable := by
  simp only [Module.sign, Module.digest] at e
  split at e; swap; · cases e
  refine ⟨?_, by simpa [key, Module.rfc, Sp800208.PrivateKey.Usable, Nat.succ_mul]⟩
  split at e <;> split at e <;> cases e
  all_goals constructor <;> intro <;> first | assumption | contradiction

/-! ### 7.2.2 -/

open Sp800208 (External.keygen External.keygen.while bottom)
open Device (target Bottom)
variable [T : Sp800208.TwoLayers] {skip : Nat → Nat} {S_XMSS SK_PRF : Nat → shape.f.Draw} {modules : Sp800208.Modules}

/-- 7.2.2: the first text lists what the modules contribute by `t`, and the second by the number of the request. -/
def Lists (modules : Sp800208.Modules) (skip : Nat → Nat) (S_XMSS SK_PRF : Nat → shape.f.Draw) : Prop :=
  ∀ j, modules.skip (target skip j) = skip j ∧ modules.S_XMSS (target skip j) = (S_XMSS j).output ∧
    modules.SK_PRF (target skip j) = (SK_PRF j).output

omit T in
/-- Every list of the first kind gives one of the second. -/
theorem exists_lists (modules) : ∃ skip S_XMSS SK_PRF, Lists modules skip S_XMSS SK_PRF := by
  let t : Nat → Nat := Nat.rec 0 fun _ t => t + modules.skip t + 1
  have (j : Nat) : target (fun j => modules.skip (t j)) j = t j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Device.target_succ, ih]
  exact ⟨fun j => modules.skip (t j), fun j => ⟨_, le_rfl, modules.S_XMSS (t j)⟩,
    fun j => ⟨_, le_rfl, modules.SK_PRF (t j)⟩, by simp [Lists, this]⟩

/-- The place of bottom tree `t`. -/
def low (t : Nat) (ht : t < 2 ^ shape.k) : Place shape := ⟨bottom, ⟨t, by simpa [T.two] using ht⟩⟩

/-- The top module `K` at index `i`, in the first text. -/
def high (K : Module shape) (i : Nat) : Sp800208.PrivateKey Sp800208.top := ⟨K.rfc i, ⟨0, Nat.two_pow_pos _⟩⟩

/-- What the first text keeps of a bottom tree. -/
def entry (B : Bottom shape) : Nat × Sp800208.Signature := (B.SigPK.idx, string B.SigPK)
def held (K : Module shape) : Sp800208.PrivateKey bottom :=
  ⟨K.rfc (K.place.t * 2 ^ shape.k + K.spent), K.place.t % _, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem held_eq {K : Module shape} {t ht} (h : K.place = low t ht) : held K = key (low t ht) K := by
  obtain ⟨⟨_, _, _⟩, _, _, _⟩ := K; subst h
  exact congrArg (Sp800208.PrivateKey.mk _) (Fin.ext (Nat.mod_eq_of_lt (low t ht).t.isLt))

section
variable (skip S_XMSS SK_PRF) (K : Module shape)

/-- The definition of `Device.keyGen` from request `j` on. -/
private def answered (j : Nat) : List {j // target skip j < 2 ^ shape.k} :=
  (List.range' j (2 ^ shape.k - j)).filterMap fun j =>
    if h : skip j = 0 ∧ target skip j < 2 ^ shape.k then some ⟨j, h.2⟩ else none
private def last {p : Nat → Prop} (j : Nat) (l : List (Subtype p)) : Nat := (l.getLast?.map (·.val + 1)).getD j
private def fails (j : Nat) : Bool := (S_XMSS j).output.isNone || (SK_PRF j).output.isNone
private def attempt (j : {j // target skip j < 2 ^ shape.k}) : Except Refusal (Bottom shape) := do
  let B ← keyGen (S_XMSS j) (SK_PRF j) (.below (low _ j.2) (by simp [low, T.two]) K.public)
  let (SigPK, _) ← {K with spent := ⟨target skip j, by omega⟩}.sign B.public.root
  return ⟨B, SigPK⟩
private def rest (j count : Nat) : Option (List (Bottom shape) × Nat) :=
  let kept := (answered skip j).take count
  if kept.length < count then none
  else if (List.range' j (last j kept - j)).any (fails S_XMSS SK_PRF) then none
  else (kept.mapM (attempt skip S_XMSS SK_PRF K)).toOption.map (·, last j kept)

private theorem keyGen_rest (count) : (Device.keyGen skip T.two K count S_XMSS SK_PRF).toOption =
    (rest skip S_XMSS SK_PRF K 0 count).map (Prod.map id (target skip)) := by
  simp only [Device.keyGen, rest, Device.answered, List.range_eq_range']
  change Except.toOption (if ((answered skip 0).take count).length < count then _ else
    if (List.range' 0 (last 0 ((answered skip 0).take count) - 0)).any (fails S_XMSS SK_PRF) then _ else
      ((answered skip 0).take count).mapM (attempt skip S_XMSS SK_PRF K) >>= _) = _
  split; · rfl
  split; · rfl
  cases List.mapM (attempt _ _ _ K) _ <;> rfl

omit s T in
private theorem le_target (j) : j ≤ target skip j := Nat.le_add_right ..

omit s T in
private theorem target_mono : Monotone (target skip) :=
  monotone_nat_of_le_succ fun j => by rw [Device.target_succ]; omega

omit T in
private theorem answered_eq (j) : answered skip j =
    if h : target skip j < 2 ^ shape.k then (if skip j = 0 then [⟨j, h⟩] else []) ++ answered skip (j + 1) else [] := by
  have := le_target skip j
  split
  · rw [answered, show 2 ^ shape.k - j = 2 ^ shape.k - (j + 1) + 1 by omega, List.range'_succ, List.filterMap_cons]
    by_cases skip j = 0 <;> simp [*, answered]
  · refine List.filterMap_eq_nil_iff.2 fun i hi => dif_no (fun h => ?_) ..
    have := target_mono skip (List.mem_range'_1.1 hi).1; omega

omit T in
private theorem le_last (j count) : j ≤ last j ((answered skip j).take count) := by
  unfold last
  rcases e : ((answered skip j).take count).getLast? with _ | a
  · rfl
  · obtain ⟨i, hi, e⟩ := List.mem_filterMap.1 (List.mem_of_mem_take (List.mem_of_getLast? e))
    have := (List.mem_range'_1.1 hi).1
    split at e <;> cases e; simp; omega

private theorem rest_succ (j count) : rest skip S_XMSS SK_PRF K j (count + 1) =
    if h : target skip j < 2 ^ shape.k then
      if fails S_XMSS SK_PRF j then none
      else if skip j = 0 then (attempt skip S_XMSS SK_PRF K ⟨j, h⟩).toOption.bind fun B =>
        (rest skip S_XMSS SK_PRF K (j + 1) count).map (Prod.map (B :: ·) id)
      else rest skip S_XMSS SK_PRF K (j + 1) (count + 1)
    else none := by
  have range (c) : List.range' j (last (j + 1) ((answered skip (j + 1)).take c) - j) =
      j :: List.range' (j + 1) (last (j + 1) ((answered skip (j + 1)).take c) - (j + 1)) := by
    have := le_last skip (j + 1) c
    rw [← List.range'_succ]; congr 1; omega
  rw [rest, answered_eq]
  split; swap; · simp
  by_cases z : skip j = 0
  · have (l : List {j // target skip j < 2 ^ shape.k}) (h) : last j (⟨j, h⟩ :: l) = last (j + 1) l := by
      cases l <;> simp [last, List.getLast?_cons]
    simp only [z, ↓reduceIte, List.singleton_append, List.take_succ_cons, this, range, rest, List.any_cons,
      List.mapM_cons, List.length_cons, Nat.add_lt_add_iff_right]
    cases attempt .. <;> cases List.mapM (attempt _ _ _ K) _ <;>
      (simp [Except.toOption, Except.bind, bind, pure, Except.pure]; try grind)
  · simp only [z, ↓reduceIte, List.nil_append, rest]
    split; · simp
    have : last j ((answered skip (j + 1)).take (count + 1)) =
        last (j + 1) ((answered skip (j + 1)).take (count + 1)) := by
      cases e : (answered skip (j + 1)).take (count + 1) <;> simp_all [last, List.getLast?_cons]
    simp only [this, range, List.any_cons]; grind

end

variable {K : Module shape}

theorem usable (i) : (high K i).Usable ↔ i < 2 ^ shape.k := by simp [high, Module.rfc, Sp800208.PrivateKey.Usable]

variable (hK : K.place = ⟨Sp800208.top, ⟨0, Nat.two_pow_pos _⟩⟩)
include hK

theorem sign_high {i : Nat} (hi : i < 2 ^ shape.k) (M : 𝔹 shape.f.n) (h₁ h₂) : ∃ Sig K',
    {K with spent := ⟨i, by omega⟩}.sign M = .ok (Sig, K') ∧ string Sig = (XMSS'_sign M (high K i) h₁ h₂).2 := by
  obtain ⟨⟨_, S, SEED⟩, R, r, _⟩ := K
  subst hK
  let K : Module shape := ⟨⟨⟨Sp800208.top, ⟨0, Nat.two_pow_pos _⟩⟩, S, SEED⟩, R, r, ⟨i, by omega⟩⟩
  obtain e : key K.place K = high K i := by simp [key, high, K]
  change (high K i).Usable at h₂
  change ∃ _ _, K.sign M = _ ∧ _ = (XMSS'_sign M (high K i) h₁ h₂).2
  generalize high K i = SK at *; subst e
  have := sign K M h₁ h₂
  rcases e : K.sign M with _ | ⟨Sig, K'⟩ <;> rw [e] at this
  · cases this
  · exact ⟨_, _, rfl, congrArg Prod.snd (Option.some.inj this)⟩

private theorem while_eq (hl : Lists modules skip S_XMSS SK_PRF) {j} (ht : target skip j < 2 ^ shape.k) :
    (∀ B, attempt skip S_XMSS SK_PRF K ⟨j, ht⟩ = .ok B → B.SigPK.idx = target skip j) ∧
    External.keygen.while modules K.public.bytes (high K (target skip j)) (target skip j) =
      if fails S_XMSS SK_PRF j then none
      else if skip j = 0 then (attempt skip S_XMSS SK_PRF K ⟨j, ht⟩).toOption.map fun B =>
        (high K (target skip (j + 1)), target skip j, held B.module, string B.SigPK)
      else if target skip (j + 1) ≤ 2 ^ shape.k then
        External.keygen.while modules K.public.bytes (high K (target skip (j + 1))) (target skip (j + 1))
      else none := by
  have gen := keyGen_below (S_XMSS j) (SK_PRF j) (low _ ht) (by simp [low, T.two]) K.public
    fun e => absurd e (by simp [low, T.two])
  rw [External.keygen.while, dif_yes (by simpa [T.two] using ht), (hl j).1, (hl j).2.1, (hl j).2.2, Device.target_succ]
  erw [← gen]
  simp only [fails, attempt, keyGen, Draw.get]
  obtain hS | ⟨S, hS⟩ := (S_XMSS j).output.eq_none_or_eq_some <;> simp only [hS]; · exact ⟨nofun, rfl⟩
  obtain hR | ⟨R, hR⟩ := (SK_PRF j).output.eq_none_or_eq_some <;> simp only [hR]; · exact ⟨nofun, rfl⟩
  obtain ⟨Sig, K', e, e'⟩ := sign_high hK ht (Tree.public ⟨low _ ht, S, K.SEED⟩).root (by simp; rfl) ((usable _).2 ht)
  have idx := (getIdx_string Sig).1
  rw [e', (Sp800208.sign_spec ..).2] at idx
  simp only [Option.elim, Except.toOption, bind, Except.bind, pure, Except.pure, Option.map_some,
    Sp800208.sign_spec]
  erw [e, Option.bind_some]
  refine ⟨fun B e => by cases e; exact idx.symm, ?_⟩
  change (if _ : (high K (target skip j + skip j)).Usable then if target skip j + skip j ≠ _ then _ else _ else _) = _
  by_cases z : skip j = 0
  · simp only [z, Nat.add_zero, usable, ht, ↓reduceDIte, ne_eq, not_true, ↓reduceIte, parts]
    exact congrArg₂ (fun a b => some (_, _, a, b)) (held_eq rfl).symm e'.symm
  · simp [z, usable]; rfl

private theorem loop (hl : Lists modules skip S_XMSS SK_PRF) {α : Type} {f}
    (hf : ∀ (a : α) M t SigPK SK, f a (M, t, SigPK, SK) = (External.keygen.while modules K.public.bytes M t).bind
      fun (M, t, sk, Sig) => some (ForInStep.yield (M, t + 1, SigPK ++ [(t, Sig)], SK ++ [sk])))
    (l : List α) (j SigPK SK) :
    forIn l (high K (target skip j), target skip j, SigPK, SK) f = (rest skip S_XMSS SK_PRF K j l.length).map
      fun (B, i) => (high K (target skip i), target skip i, SigPK ++ B.map entry, SK ++ B.map (held ·.module)) := by
  induction hn : 2 ^ shape.k - j using Nat.strongRecOn generalizing j l SigPK SK with | _ _ ih => ?_
  rcases l with _ | ⟨a, l⟩
  · simp [rest, last, Except.toOption, pure, Except.pure]
  have := le_target skip j
  rw [List.length_cons, rest_succ, List.forIn_cons, hf]
  by_cases ht : target skip j < 2 ^ shape.k; swap
  · rw [External.keygen.while, dif_no (by simpa [T.two] using ht), dif_no ht]; rfl
  replace ih := fun l SigPK SK => ih _ (by omega) l (j + 1) SigPK SK rfl
  have ⟨idx, e⟩ := while_eq hK hl ht
  rw [e, dif_yes ht]
  split; · rfl
  split
  · rcases e : attempt .. with _ | B; · rfl
    have : target skip j + 1 = target skip (j + 1) := by simp [Device.target_succ, *]
    simp [Except.toOption, this, ih, entry, idx B e, Function.comp_def]
  · split
    · rw [← List.length_cons (a := a), ← ih, List.forIn_cons, hf]
    · rw [rest_succ, dif_no (by omega)]; rfl

omit hK in
theorem device_keyGen (hl : Lists modules skip S_XMSS SK_PRF) (count) (S SEED R : shape.f.Draw) :
    External.keygen count S.output SEED.output R.output modules = Except.toOption do
      let top ← keyGen S R (.top SEED)
      let (B, _) ← Device.keyGen skip T.two top count S_XMSS SK_PRF
      return (top.public.bytes, B.map entry, B.map (held ·.module)) := by
  have place : Place.top shape = ⟨Sp800208.top, ⟨0, Nat.two_pow_pos _⟩⟩ := by
    have (L L' : Fin d) (e : L = L') : (⟨L, 0⟩ : Place shape) = ⟨L', 0⟩ := e ▸ rfl
    exact this _ _ (Fin.ext (by simp [T.two]))
  have gen : ∀ PK_MT, (keyGen S R (.top SEED)).toOption.map (fun K => (high K 0, K.public.bytes)) = XMSS'_keyGen
      Sp800208.top ⟨0, Nat.two_pow_pos _⟩ PK_MT S.output (fun _ => SEED.output) R.output := by
    have := keyGen_top S R SEED
    rw [place] at this
    intro PK_MT; rw [← this]
    obtain ⟨_, _, _ | _⟩ := S <;> obtain ⟨_, _, _ | _⟩ := SEED <;> obtain ⟨_, _, _ | _⟩ := R <;>
      simp [keyGen, Draw.get, key, high, Except.toOption, bind, Except.bind, pure, Except.pure]
  rw [External.keygen, ← gen]
  rcases e : keyGen S R (.top SEED) with _ | K; · rfl
  have hK : K.place = .top _ := by
    obtain ⟨_, _, _ | _⟩ := S <;> obtain ⟨_, _, _ | _⟩ := SEED <;> obtain ⟨_, _, _ | _⟩ := R <;> cases e; rfl
  refine (congrArg (· >>= _) (loop (hK.trans place) hl (fun _ _ _ _ _ => rfl) (List.finRange count) 0 [] [])).trans ?_
  have := keyGen_rest skip S_XMSS SK_PRF K count
  rw [List.length_finRange]
  change _ = Except.toOption (Device.keyGen .. >>= _)
  rcases e : Device.keyGen .. with _ | _ <;> rw [e] at this <;>
    cases e : rest .. <;> rw [e] at this <;> cases this <;> rfl

omit hK in
theorem device_sign {t ht} (hK : K.place = low t ht) (B : List (Bottom shape)) (M hM hi) :
    (do Device.sign (B.map Bottom.SigPK) (← K.sign M).1).toOption =
      (Sp800208.External.sign M (held K) (B.map entry) hM hi).map (·.2.toList) := by
  obtain ⟨⟨_, S, SEED⟩, R, r, i⟩ := K
  subst hK
  revert hi; rw [held_eq (ht := ht) rfl]; intro hi
  have := sign ⟨⟨low t ht, S, SEED⟩, R, r, i⟩ M ⟨nofun, fun _ => hM⟩ hi
  rcases e : Module.sign .. with _ | ⟨Sig, K'⟩ <;> rw [e] at this
  · cases this
  have lookup (B : List (Bottom shape)) (t) :
      (B.map entry).lookup t = ((B.map Bottom.SigPK).find? (·.idx.val = t)).map string := by
    induction B with
    | nil => rfl
    | cons b B ih => by_cases e : b.SigPK.idx = t <;> simp [entry, List.lookup_cons, e, ih, beq_false_of_ne, Ne.symm]
  unfold Sp800208.External.sign
  erw [← Option.some.inj this]
  simp only [getIdx_string, lookup, ← Nat.div_mul_self_eq_mod_sub_self, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  change (Device.sign _ Sig).toOption = _
  rw [Device.sign]
  cases List.find? ..; · rfl
  exact congrArg some ((congrArg₂ _ (string_eq ..) (getIdx_string _).2).symm.trans Vector.toList_append.symm)

end

/-! ## 8.1: XMSS -/

variable {S : Shape} (one : S.d = 1)
include one

theorem one_layer (P : Place S) : P.L.val = 0 ∧ P.t.val = 0 ∧ P.start = .zero := by
  have L : P.L.val = 0 := by omega
  have t : P.t.val = 0 := by simpa [one] using P.t.isLt
  exact ⟨L, t, by rw [Place.start, t, L]; exact congrArg Address.mk (by decide +kernel)⟩

theorem XMSS_keyGen (S_XMSS SK_PRF SEED : S.f.Draw) :
    (keyGen S_XMSS SK_PRF (.top SEED)).toOption.map (fun K => (K.rfc K.spent, K.public.bytes)) =
      @Sp800208.XMSS_keyGen (xmss (family S.f) S) S_XMSS.output SK_PRF.output SEED.output := by
  obtain ⟨_, _, _ | s⟩ := S_XMSS; · rfl
  obtain ⟨_, _, _ | R⟩ := SK_PRF <;> obtain ⟨_, _, _ | SEED⟩ := SEED; iterate 3 rfl
  have : @Sp800208.wots_sk (family S.f) _ ⟨S.range.2.1⟩ s SEED (Place.top S).start =
      fun i : Fin (2 ^ S.k) => Tree.wots_sk ⟨.top S, s, SEED⟩ i :=
    funext fun i => congrArg Vector.ofFn (funext (sk ⟨.top S, s, SEED⟩ i))
  simp only [Sp800208.XMSS_keyGen, XMSS_keyGen.delayed, Option.bind_eq_bind, Option.bind_some, get_treeHash_root,
    ← (one_layer one (.top S)).2.2, this]
  erw [← Module.node_eq ⟨⟨.top S, s, SEED⟩, R, _, 0⟩]; rfl

theorem XMSS_sign (K : Module S) (M hM hi) :
    (K.sign M).toOption.map (fun x =>
      (x.2.rfc x.2.spent, x.1.bytes 4 (by have := S.range; simp [Shape.h, one]; omega))) =
      some (Prod.map id Vector.toList (@XMSS_sign S.xmss M (K.rfc K.spent) hM hi)) := by
  have ⟨L, t, e⟩ := one_layer one K.place
  rw [Module.sign, dif_yes (show K.spent.val < 2 ^ S.k from hi)]
  simp only [Rfc8391.XMSS_sign, ← e, Module.digest, L, Nat.lt_irrefl, ↓reduceIte, dif_yes (show S.f.Takes _ from hM),
    Place.index, t, Nat.zero_mul, Nat.zero_add]
  erw [K.treeSig_eq]
  exact congrArg (fun x => some (_, x)) (by simp only [Signature.bytes, Signature.reduced, Vector.toList_append]; rfl)

end Standards.Sp800208Second.Agree
