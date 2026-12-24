import Vrf.Transparency.Proof.Bytes.Sound
/-! # The system is the crate's, and what counts as the same statement -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Math Vrf.Vole Vrf.Vole.Sound Function Nizk
variable {cap : ℕ} {h : ∀ long, Builds long} {D t cn : ℕ} {g : Full cap}

theorem val_pub (n c) : (val g (pub n c)).pair = (n % 2 ^ 128, num320 c) ∧ (val g (pub n c)).c = c := by
  refine ⟨Prod.ext ?_ rfl, rfl⟩
  have := Nat.bodd_add_div2 n
  show 2 * (n / 2 % 2 ^ 127) + n.bodd.toNat = n % 2 ^ 128
  rw [Nat.div2_val] at this; have := n.bodd.toNat_le; omega
theorem hashed_pub (n c) : val g (hashed (val g (pub n c))) = true := by
  rw [hashed, val_map, (val_pub n c).1, (val_pub n c).2, decide_eq_true_eq]
  have : (n % 2 ^ 128).bodd = n.bodd := toNat_inj (by rw [← Nat.mod_two_of_bodd, ← Nat.mod_two_of_bodd]; omega)
  simp only [pub, val_bind, val_pure, Nat.mod_mod, this]
  congr 1
  exact Fin.ext (by simp only [word, Fin.val_ofNat]; omega)
theorem val_all' (l : List Pub) : val g (l.allM hashed) = true ↔ ∀ p ∈ l, val g (hashed p) = true := by
  induction l with
  | nil => simp
  | cons p l ih => rw [allM_cons, val_bind, val_ite, List.forall_mem_cons, ← ih]; cases val g (hashed p) <;> simp
theorem lookup_cast {long kn n n'} {s : (lookups long n).St} {s' : (lookups long n').St} (e : n = n') (a : s.1 = s'.1)
    (b : List.ofFn s.2 = List.ofFn s'.2) : lookupItem (cap := cap) long kn s = lookupItem long kn s' := by
  subst e; rw [Prod.ext a (List.ofFn_injective b)]
theorem sized_eq {β : Type 1} (p p' : Pub) (l : List (F320 × F320)) (no : β) (yes) : sized p p' (l.map (·.1)) (l.map (·.2)) no yes =
    if p.odd ≠ p'.odd ∧ l.length.log2 - 15 ≤ 5 ∧ l.length = 2 ^ (15 + (l.length.log2 - 15)) then
      yes (l.length.log2 - 15) (rotate p p' (fun i => (l.map (·.1))[i.val]!) fun i => (l.map (·.2))[i.val]!) else no := by
  unfold sized
  generalize e : (l.map (·.1)).length = n
  obtain rfl : l.length = n := by simpa using e
  simp only [List.length_map, and_true]
theorem prove_eq {long c k} (ok : (jobOf (cap := cap) h D (long, c)).ok) (lv : Live (long, c)) : (system h D t cn).prove (long, c) ⟨long, k⟩ =
    sample (unif (Fin 2048 → Word 128)) >>= fun coins =>
      (jobOf h D (long, c)).F.proveTo cn (read coins) (jobOf (cap := cap) h D (long, c)).s ((jobOf (cap := cap) h D (long, c)).fill k) :=
  (if_pos ⟨ok, lv⟩).trans (congrArg (Option.elim · _ _) (dif_pos rfl))
section Any
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (g : (z : Z) → V z)
theorem val_search (h rv l) : val g (O.search h rv l) = l.findSome? fun i => (val g (O.C.last h i)).bind fun c =>
    if c = 0 then none else (val g (rv c)).map (i, c, ·) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [Ops.search, val_bind, List.findSome?_cons]
    rcases val g (O.C.last h i) with _ | c
    · exact ih
    by_cases z : c = 0
    · simp only [if_pos z, Option.bind_some, ih]
    · simp only [if_neg z, Option.bind_some, val_bind]
      rcases val g (rv c) with _ | o
      exacts [ih, rfl]
theorem val_prove (n k x w) : (val g (({ O with nonce := n, coins := k } : Ops R Z V).prove x w)).map (fun π => ({ π with } : Proof O)) =
    let σ := val g (O.salt x.1 (val g n)); let κ := val g (k x.1 σ w)
    let r := val g (O.upto x w σ (val g (O.T.grow σ κ.1 (w ∘ .inl))) κ.2)
    (val g (O.search r.1 (O.T.reveal σ κ.1 (w ∘ .inl)) (List.finRange _))).map fun y => r.2 y.2.1 (val g n) y.1 y.2.2 := by
  rw [(Ops.parts _).1]
  simp only [val_bind, val_map, val_search, Ops.upto, val_pure, Option.map_map]
  rfl
end Any
theorem findSome_blocks {β : Type} (f : ℕ → Option β) (N : ℕ) :
    (List.range (128 * N)).findSome? f = (List.range N).findSome? fun a => (List.range 128).findSome? fun b => f (128 * a + b) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [mul_add, mul_one, List.range_add, List.findSome?_append, ih, List.range_succ (n := N), List.findSome?_append, List.findSome?_map]; simp [comp_def]
theorem findSome_congr {α β : Type} {f f' : α → Option β} {l : List α} (h : ∀ a ∈ l, f a = f' a) : l.findSome? f = l.findSome? f' := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.findSome?_cons, List.findSome?_cons, h a (.head _), ih fun a m => h a (.tail _ m)]
theorem findSome_one {β : Type} {f : ℕ → Option β} {n k : ℕ} (hk : k < n) (h : ∀ b < n, b ≠ k → f b = none) : (List.range n).findSome? f = f k := by
  rcases e : (List.range n).findSome? f with _ | y
  · exact (List.findSome?_eq_none_iff.1 e k (List.mem_range.2 hk)).symm
  · obtain ⟨b, m, e⟩ := List.exists_of_findSome?_eq_some e
    by_cases c : b = k
    exacts [c ▸ e.symm, nomatch (h b (List.mem_range.1 m) c).symm.trans e]
theorem val_find (x : Item cap) (σ a h l) : val g (x.F.find σ a h l) = l.findSome? fun i =>
    (Form.pass i ((g (.last h i)).val % 2 ^ 137)).bind fun y => (val g (x.O.T.reveal σ a 0 y.2)).map (y.1, y.2, ·) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [Form.find, val_bind, List.findSome?_cons, show val g (H 137 (.last h i)) = (g (.last h i)).val % 2 ^ 137 from rfl]
    rcases Form.pass i _ with _ | y
    · exact ih
    refine (val_bind ..).trans ?_
    rw [Option.bind_some]
    rcases val g (x.O.T.reveal σ a 0 y.2) with _ | o
    exacts [ih, rfl]
theorem find_eq (x : Item cap) (σ a h) : val g (x.F.find σ a h.1 (List.range (2 ^ 32))) =
    val g (x.O.search h (x.O.T.reveal σ a 0) (List.finRange _)) := by
  have e (n) (hn : n = 39) : List.finRange (2 ^ n) = (List.range (128 * 2 ^ 32)).map (word n) := by
    rw [show 128 * 2 ^ 32 = 2 ^ n by rw [hn]; norm_num, ← List.map_coe_finRange_eq_range, List.map_map]
    exact (List.map_id _).symm.trans (List.map_congr_left fun i _ => Fin.ext (Nat.mod_eq_of_lt i.2).symm)
  rw [val_find, val_search]
  refine .trans ?_ (congrArg (List.findSome? _) (e 39 rfl)).symm
  refine .trans ?_ (List.findSome?_map.trans (findSome_blocks _ _)).symm
  refine findSome_congr fun i hi => ?_
  have hi := List.mem_range.1 hi
  have v (b) (hb : b < 128) : val g (x.O.C.last h (word 39 (128 * i + b))) = let y := (g (.last h.1 i)).val % 2 ^ 137
      if field y 128 9 = 0 ∧ field y 121 7 = b then some (bits spotNo y) else none := by
    have a : (word 39 (128 * i + b)).val = 128 * i + b := Nat.mod_eq_of_lt (by omega)
    show (fun y => if field y 128 9 = 0 ∧ field y 121 7 = (word 39 (128 * i + b)).val % 128 then some (bits spotNo y) else none)
      ((g (.last h.1 ((word 39 (128 * i + b)).val / 128))).val % 2 ^ 137) = _
    rw [a, show (128 * i + b) / 128 = i by omega, show (128 * i + b) % 128 = b by omega]
  refine .trans ?_ (findSome_one (n := 128) (field_lt ((g (.last h.1 i)).val % 2 ^ 137) 121 7) fun b hb n =>
    congrArg (Option.bind · _) ((v b hb).trans (if_neg fun c => n c.2.symm))).symm
  refine .trans ?_ (congrArg (Option.bind · _) (v _ (field_lt ..))).symm
  dsimp only [Form.pass]
  by_cases p : field ((g (.last h.1 i)).val % 2 ^ 137) 128 9 = 0
  · by_cases z : (bits spotNo ((g (.last h.1 i)).val % 2 ^ 137) : G.Chal) = 0
    · rw [if_neg fun c => c.2 z, if_pos ⟨p, rfl⟩]; exact (if_pos z).symm
    · rw [if_pos ⟨p, z⟩, if_pos ⟨p, rfl⟩]; exact (if_neg z).symm
  · rw [if_neg fun c => p c.1, if_neg fun c => p c.1]; rfl
theorem noDraw_prove {x : Item cap} (pl : x.Plain) (coins w) : NoDraw (x.F.prove coins x.s w) :=
  noDraw_map _ ((pl.ops coins).noDraw_prove trivial (fun _ _ => noDraw_map _ (Item.brief_children ..).1) _ _)
theorem fixed_prove {x : Item cap} (pl : x.Plain) (coins w) : fixed g (x.F.proveTo (2 ^ 32) coins x.s w) = fixed g (x.F.prove coins x.s w) := by
  rw [fixed_eq_val g (pl.proveTo ..).1, fixed_eq_val g (noDraw_prove pl coins w)]
  have := congrArg (Option.map fun π : Proof x.O => x.F.encode (coins := 0) { π with })
    (val_prove x.O g (pure (coins 0)) (x.F.ops coins).coins (x.s, x.L.say x.s (Sum.elim 0 w)) (Sum.elim 0 w))
  rw [Option.map_map] at this
  refine congrArg _ (.trans ?_ (this.symm.trans (val_map ..).symm))
  rw [Form.proveTo, val_bind, val_bind, val_bind, val_map]
  refine (congrArg (Option.map _) (find_eq x ..)).trans ?_
  rw [Option.map_map, show (Sum.elim 0 w ∘ .inl : Bits x.S.Head) = 0 from funext (·.elim)]
  rfl
theorem fixed_draw {α β : Type} (μ : PMF α) {p q : α → Run cap β} (e : ∀ a, fixed g (p a) = fixed g (q a)) :
    fixed g (sample μ >>= p) = fixed g (sample μ >>= q) := by rw [fixed_bind, fixed_bind, funext e]
theorem prove_cast {long n n' c k} {s : (lookups long n).St} {s' : (lookups long n').St} (e : n = n') (a : s.1 = s'.1)
    (b : List.ofFn s.2 = List.ofFn s'.2) : (lookup (cap := cap) long n false).prove c s ((direct ..).fill (keys long) s fun _ => k) =
      (lookup long n' false).prove c s' ((direct ..).fill (keys long) s' fun _ => k) := by
  subst e; rw [Prod.ext a (List.ofFn_injective b)]
theorem crate : Crate := by
  intro cap h t long
  refine ⟨fun p π => ?_, fun p p' l π => ?_, fun g p n x π y hy hp => ?_, fun g b p hp => ?_, fun g p k lv => ?_, fun g p k n x hn => ?_, fun g p p' l k lv ok => ?_⟩
  · rw [verify_eq']; exact bind_congr fun b => if_congr (and_iff_right trivial) rfl rfl
  · rw [verify_eq']
    refine bind_congr fun b => ?_
    rw [verifyRotation, sized_eq, ← ite_and]; exact if_congr and_comm (by dsimp only [jobOf, job]; rfl) rfl
  · simp only [verifyLabels, val_bind, val_each, val_pure, Option.mem_def] at hy
    split at hy <;> cases hy
    obtain ⟨a, b⟩ := ‹_ ∧ _›
    rw [verify_eq', val_bind, val_ite, if_pos ⟨(List.length_ofFn ..).trans_le b, (val_all' _).2 (by simpa [Claim.says, Says.pubs] using hp)⟩]
    have := lookup_cast (cap := cap) (long := long) (kn := false) (s := (p, fun i => (val g (input (x i)), el (number ((π.drop (40 * i.val)).take 40)))))
      (s' := (p, List.get (List.ofFn fun i => (val g (input (x i)), el (number ((π.drop (40 * i.val)).take 40)))))) (List.length_ofFn ..).symm rfl
      (List.ofFn_get _).symm
    exact (congrArg (fun y : Item cap => val g (y.F.verify y.s (π.drop (40 * n)))) this).symm.trans a
  · rw [readPub, val_ite] at hp
    split at hp
    · rw [val_map] at hp; cases hp; exact hashed_pub ..
    · cases hp
  · exact (congrArg (fixed g) (prove_eq (D := 2 ^ 16) (c := .key p) trivial lv)).trans (fixed_draw _ fun c => fixed_prove (kind (D := 2 ^ 16) (h := h) (long, .key p) trivial).plain ..)
  · intro l lv
    have ok : (jobOf (cap := cap) h (2 ^ 16) (long, .labels p l)).ok := (List.length_ofFn ..).trans_le hn
    rw [prove_eq ok lv, _root_.map_bind]
    refine fixed_draw _ fun c => ?_
    rw [proveLabels, fixed_bind_val g (p := each n fun i => input (x i)) (noDraw_each fun _ => noDraw_map _ (brief_H ..).1), val_each, fixed_map, fixed_map,
      fixed_prove (kind (long, .labels p l) ok).plain]
    simp only [if_pos (show n ≤ 65536 from hn)]
    exact congrArg _ (congrArg (fixed g) (prove_cast (long := long) (c := read c) (k := k.1) (s := (p, fun i => (val g (input (x i)), (keys long).label k.1 p (val g (input (x i)))))) (s' := (p, l.get))
      (List.length_ofFn ..).symm rfl (List.ofFn_get _).symm))
  · refine (congrArg (fixed g) (prove_eq (D := 2 ^ 16) ok lv)).trans (fixed_draw _ fun c => ?_)
    rw [proveRotation, sized_eq, if_pos (by exact ok)]
    exact (fixed_prove (kind (D := 2 ^ 16) (h := h) (long, .rotation p p' l) (by exact ok)).plain _ _).trans (by dsimp only [jobOf, job]; rfl)
theorem sameMeans : SameMeans := by
  intro cap h D t cn g s s' v
  obtain ⟨ok, p⟩ : (jobOf (cap := cap) h D s).ok ∧ _ := v s (.head _)
  obtain ⟨ok', p'⟩ : (jobOf (cap := cap) h D s').ok ∧ _ := v s' (.tail _ (.head _))
  clear v
  have sw (l : List (F320 × F320)) : (l.map Prod.swap).map Prod.swap = l := by simp
  constructor
  · rintro ⟨e, y⟩
    replace y : (jobOf (cap := cap) h D s).F.ℓ = (jobOf (cap := cap) h D s').F.ℓ := congrArg (·.headI.1) y
    obtain ⟨a, q | ⟨q, l⟩ | ⟨q, r, l⟩⟩ := s <;> obtain ⟨b, q' | ⟨q', l'⟩ | ⟨q', r', l'⟩⟩ := s' <;> try exact Stmt.noConfusion e
    · cases pub_eq (p _ (.head _)) (p' _ (.head _)) (Stmt.key.inj e)
      cases bits_inj (show stringBits a = stringBits b by have : 1 * stringBits a + 0 * 320 = 1 * stringBits b + 0 * 320 := y; omega); exact .inl rfl
    · obtain ⟨e₁, e₂⟩ := Stmt.lookup.inj e
      cases pub_eq (p _ (.head _)) (p' _ (.head _)) e₁
      have k (l : List (F320 × F320)) : (List.ofFn fun i => (num320 (q.α * (l.get i).1 + q.β), num320 (l.get i).2)) =
        l.map fun u => (num320 (q.α * u.1 + q.β), num320 u.2) := by rw [← List.ofFn_get l, List.map_ofFn, List.ofFn_get]; rfl
      obtain rfl : l = l' := List.map_injective_iff.2 (fun u v c => Prod.ext
        (mul_left_cancel₀ q.α.ne_zero (add_right_cancel (num320_injective (Prod.mk.inj c).1))) (num320_injective (Prod.mk.inj c).2))
        ((k l).symm.trans (e₂.trans (k l')))
      cases bits_inj (show stringBits a = stringBits b by have : 1 * stringBits a + l.length * 320 = 1 * stringBits b + l.length * 320 := y; omega); exact .inl rfl
    · cases bits_inj (show stringBits a = stringBits b by have : 2 * stringBits a = 2 * stringBits b := y; omega)
      obtain ⟨e₁, e₂, -, e₃⟩ := Stmt.shard.inj e
      replace e₃ := (rows_eq q r ok.2.2).symm.trans ((rowBytes_inj e₃).trans (rows_eq q' r' ok'.2.2))
      have c {u v} (m : u ∈ [q, r]) (m' : v ∈ [q', r']) := pub_eq (p u m) (p' v m')
      unfold rotate at e₁ e₂
      split at e₁ <;> split at e₁ <;> simp only [*, if_true, if_false, Bool.false_eq_true] at e₂ e₃
      · cases c (by simp) (by simp) e₁; cases c (by simp) (by simp) e₂; exact .inl (e₃ ▸ rfl)
      · cases c (by simp) (by simp) e₁; cases c (by simp) (by simp) e₂; exact .inr (by rw [e₃]; exact congrArg (fun l => (a, Claim.rotation r q l)) (sw _).symm)
      · cases c (by simp) (by simp) e₁; cases c (by simp) (by simp) e₂; exact .inr (e₃ ▸ rfl)
      · cases c (by simp) (by simp) e₁; cases c (by simp) (by simp) e₂; cases (sw l).symm.trans ((congrArg _ e₃).trans (sw _)); exact .inl rfl
  · rintro (rfl | rfl)
    · exact ⟨rfl, rfl⟩
    obtain ⟨a, q | ⟨q, l⟩ | ⟨q, r, l⟩⟩ := s
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    have n : q.odd ≠ r.odd := ok.1
    have e₃ := (rows_eq q r ok.2.2).trans (.trans ?_ (rows_eq r q ok'.2.2).symm)
    · refine ⟨(Stmt.shard.injEq ..).mpr ⟨?_, ?_, rfl, congrArg rowBytes e₃⟩, ?_⟩
      · unfold rotate; revert n; cases q.odd <;> cases r.odd <;> simp
      · unfold rotate; revert n; cases q.odd <;> cases r.odd <;> simp
      · have (e e' s s') (c : e = e') : (shardItem (cap := cap) h a (e := e) s).F.layout = (shardItem (cap := cap) h a (e := e') s').F.layout := by
          subst c; rfl
        have := this (l.length.log2 - 15) ((l.map Prod.swap).length.log2 - 15) (jobOf (cap := cap) h D (a, .rotation q r l)).s
          (jobOf (cap := cap) h D (a, .rotation r q (l.map Prod.swap))).s (by rw [List.length_map])
        dsimp only [jobOf, job, Claim.back, shardItem] at this ⊢; exact this
    · revert n; cases q.odd <;> cases r.odd <;> simp
end Vrf.Transparency.Bytes
