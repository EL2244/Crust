import Theorems.Rfc8554.Trees

/-! The state of an HSS key, and the correctness of HSS. -/
namespace Standards.Rfc8554.HSS
open LMOTS (n p)
open LMS (m h)
variable {L : Nat}

private theorem foldlM_eq {α σ : Type} (f : σ → α → Option σ) (l : List α) (s : Option σ) :
    s.bind (l.foldlM f ·) = l.foldl (fun o i => o.bind (f · i)) s := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ← ih]; cases s <;> simp

private theorem forIn_eq {α σ : Type} (f : α → σ → Option σ) (l : List α) (s : σ) :
    (forIn l s fun a s => (f a s).bind fun s => some (.yield s)) = l.foldlM (fun s a => f a s) s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp only [List.forIn_cons, List.foldlM_cons]; cases f a s <;> simp [ih]

/-- What every pass keeps holds of the result, and the loop succeeds if every pass does. -/
private theorem foldlM_between {σ : Type} {a b : Nat} (P : Nat → Option σ → Prop)
    (f : σ → {i // a ≤ i ∧ i ≤ b} → Option σ) {s : σ} (hab : a ≤ b + 1) (start : P a (some s))
    (step : ∀ i h s, P i s → P (i + 1) (s.bind (f · ⟨i, h⟩))) : P (b + 1) ((between a b).foldlM f s) := by
  have := foldl_between P (fun o i => o.bind (f · i)) hab start step
  rwa [← foldlM_eq] at this

/-! ## One level -/

def Prv.publicKey (prv : Prv) : Bytes := @LMS.publicKey prv.lms prv.ots prv.key

theorem Prv.length_publicKey (prv : Prv) : prv.publicKey.length < limit := by
  have := @LMS.bounds prv.lms; simp only [publicKey]; bound

/-- `next` is the tree of `prv` with the next leaf number. -/
def Prv.Next (prv next : Prv) : Prop :=
  ∃ hq : prv.q < 2 ^ prv.h, next =
    {prv with key := let _ := prv.lms; let _ := prv.ots; {prv.key with q := ⟨prv.q + 1, Nat.succ_lt_succ hq⟩}}

/-- `prv` is the key that the random strings give. -/
def Level.Gives (P : Level) (random : P.Random) (prv : Prv) : Prop :=
  ∃ key, @LMS.generatePrivateKey P.lms P.ots random = some key ∧ prv = ⟨P, key⟩

theorem Prv.Next.same {prv next : Prv} (h : prv.Next next) :
    next.toLevel = prv.toLevel ∧ next.publicKey = prv.publicKey ∧ next.q = prv.q + 1 ∧ next.h = prv.h := by
  obtain ⟨_, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem Level.Gives.fresh {P : Level} {random prv} (h : P.Gives random prv) : prv.toLevel = P ∧ prv.q = 0 := by
  obtain ⟨key, h, rfl⟩ := h
  exact ⟨rfl, congrArg Fin.val ((@LMS.generatePrivateKey_eq_some P.lms P.ots _ _).1 h).2.1⟩

theorem generate_eq_some {P : Level} {random prv pub} :
    generate P random = some (prv, pub) → P.Gives random prv ∧ pub.toList = prv.publicKey := by
  simp only [generate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq]
  rintro ⟨key, h, rfl, rfl⟩
  exact ⟨⟨key, h, rfl⟩, rfl⟩

theorem lms_signature_eq_some {msg prv C hm S next} (hS : lms_signature msg prv C hm = some (S, next)) :
    prv.Next next ∧ ∃ S' key, @LMS.sign prv.lms prv.ots prv.key msg (C _) hm = some (S', key) ∧ S = S'.toList := by
  obtain ⟨⟨_, _⟩, key⟩ := prv
  simp only [lms_signature, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hS
  obtain ⟨⟨S', key'⟩, h, rfl, rfl⟩ := hS
  obtain ⟨hq, -, -, -, rfl⟩ := LMS.sign_eq_some.1 h
  exact ⟨⟨hq, rfl⟩, _, _, h, rfl⟩

theorem isSome_lms_signature {msg prv C hm} :
    (lms_signature msg prv C hm).isSome ↔ ¬prv.Exhausted ∧ (C prv.ots.n).isSome := by
  rw [Prv.Exhausted, Prv.q, Prv.h, ← @LMS.isSome_sign prv.lms prv.ots prv.key msg _ hm, lms_signature]
  cases @LMS.sign prv.lms prv.ots prv.key msg (C _) hm <;> simp

theorem update_eq_some {sk : PrivateKey L} {i P random C hi sk'} : sk.update i P random C hi = some sk' →
    ∃ prv S next, P.Gives random prv ∧
      lms_signature prv.publicKey sk.prv[i - 1] C prv.length_publicKey = some (S, next) ∧
      sk' = {sk with prv := (sk.prv.set i prv hi.2).set (i - 1) next (Nat.sub_lt_of_lt hi.2),
                     pub := sk.pub.set i prv.publicKey hi.2,
                     sig := sk.sig.set (i - 1) S (Nat.sub_lt_sub_right hi.1 hi.2)} := by
  intro h
  simp only [PrivateKey.update, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨⟨prv, pub⟩, h₁, ⟨S, next⟩, h₂, rfl⟩ := h
  obtain ⟨g, e⟩ := generate_eq_some h₁
  simp only [e] at h₂ ⊢
  exact ⟨prv, S, next, g, h₂, rfl⟩

/-! ## The loops -/

theorem while_eq_none {prv : Vector Prv L} {d hd} :
    sign.while prv d hd = none ↔ ∀ i (_ : i < d), prv[i].Exhausted := by
  fun_induction sign.while prv d hd <;> simp only [Prv.Exhausted] at * <;> grind

theorem while_eq_some {prv : Vector Prv L} {k hk d} (h : sign.while prv k hk = some d) :
    d.val ≤ k ∧ ¬prv[d.val - 1].Exhausted ∧ ∀ i (_ : d.val ≤ i) (_ : i < k), prv[i].Exhausted := by
  fun_induction sign.while prv k hk <;> simp only [Prv.Exhausted] at * <;> grind

/-- New key pairs at the levels from `d` on. -/
def renew (sk : PrivateKey L) (d : Nat) (P : Fin L → Level) (random : (i : Fin L) → (P i).Random)
    (C : Nat → Randomizer) (hd : 1 ≤ d) : Option (PrivateKey L) :=
  (between d (L - 1)).foldlM (init := sk) fun sk (i : {i // d ≤ i ∧ i ≤ L - 1}) =>
    sk.update i (P ⟨i, by omega⟩) (random ⟨i, by omega⟩) (C (i - 1))

theorem generateKeyPair_eq (P : Vector Level L) (random C hL) : generateKeyPair P random C hL =
    (generate P[0] (random ⟨0, by omega⟩)).bind fun x =>
      (renew ⟨.replicate L x.1, .replicate L x.2, .replicate (L - 1) [], hL⟩ 1 (P[·]) random C (by omega)).map
        fun sk => ((u32str L ++ x.2).cast (by omega), sk) := by
  simp [generateKeyPair, renew, forIn_eq, Option.map_eq_bind, Function.comp_def]

theorem sign_eq (sk : PrivateKey L) (msg random C hm) : have := sk.levels; sign sk msg random C hm =
    (sign.while sk.prv L (by omega)).bind fun d =>
      (renew sk d (sk.prv[·].toLevel) random C d.2.1).bind fun next =>
        (lms_signature msg next.prv[L - 1] (C (L - 1))).map fun x => (u32str (L - 1) ++
          (List.ofFn fun i : Fin (L - 1) => next.sig[i] ++ next.pub[i.val + 1]).flatten ++ x.1,
          {next with prv := next.prv.set (L - 1) x.2}) := by
  simp [sign, renew, forIn_eq, Vector.toList_ofFn, Option.map_eq_bind, Function.comp_def]

/-- The keys after the levels from `d` to `k - 1` have been renewed. The key at level `k - 1` has not yet signed. -/
private def Renewed (sk : PrivateKey L) (P : Fin L → Level) (random : (i : Fin L) → (P i).Random) (d k : Nat)
    (sk' : PrivateKey L) : Prop :=
  ∀ i (hi : i < L), i < k → ∃ prv, (if i < d then prv = sk.prv[i] else (P ⟨i, hi⟩).Gives (random ⟨i, hi⟩) prv) ∧
    if d ≤ i + 1 ∧ i + 1 < k then prv.Next sk'.prv[i] else sk'.prv[i] = prv

private theorem renewed {sk : PrivateKey L} {d P random C hd sk'} (hL : d ≤ L)
    (h : renew sk d P random C hd = some sk') : Renewed sk P random d L sk' ∧ sk'.pub[0]'(by omega) = sk.pub[0] := by
  have := foldlM_between (a := d) (b := L - 1) (s := sk)
    (fun k o => ∀ s, o = some s → Renewed sk P random d k s ∧ s.pub[0]'(by omega) = sk.pub[0]) _ (by omega)
    (by rintro _ ⟨⟩; exact ⟨fun i hi h => ⟨sk.prv[i], by simp [h], by rw [if_no (by omega)]⟩, rfl⟩) ?_ _ h
  · rwa [show L - 1 + 1 = L by omega] at this
  · intro k hk o ih s' hs
    obtain ⟨s, rfl, hu⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨prv, S, next, g, hS, rfl⟩ := update_eq_some hu
    obtain ⟨ih, e⟩ := ih s rfl
    refine ⟨fun i hi hik => ?_, by rw [← e]; grind⟩
    by_cases hi₁ : i = k
    · exact ⟨prv, by grind, by grind⟩
    · obtain ⟨prv', a, b⟩ := ih i hi (by omega)
      refine ⟨prv', a, ?_⟩
      have := (lms_signature_eq_some hS).1
      grind

/-! ## State -/

/-- Algorithm 7: the public key depends on level 0 only, each level has the key that its random strings give, and
each level but the last has signed once. -/
theorem generateKeyPair_state {P : Vector Level L} {random C hL pub sk}
    (h : generateKeyPair P random C hL = some (pub, sk)) : pub.toList = u32str L ++ sk.pub[0] ∧
      ∀ i : Fin L, ∃ prv, P[i].Gives (random i) prv ∧ (i.val = 0 → sk.pub[0] = prv.publicKey) ∧
        if i + 1 < L then prv.Next sk.prv[i] else sk.prv[i] = prv := by
  simp only [generateKeyPair_eq, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨prv₀, pub₀⟩, h₀, _, h, rfl, rfl⟩ := h
  obtain ⟨g, e⟩ := generate_eq_some h₀
  obtain ⟨r, e'⟩ := renewed hL.1 h
  refine ⟨by simp [e', Vector.toList_cast], fun ⟨i, hi⟩ => ?_⟩
  obtain ⟨prv, a, b⟩ := r i hi hi
  by_cases hi₀ : i = 0
  · subst hi₀; simp at a b; subst a; exact ⟨_, g, by simp [e', e], by simpa⟩
  · exact ⟨prv, by simpa [show ¬i < 1 by omega] using a, by simp [hi₀], by simpa using b⟩

/-- Algorithm 8 and 6.2: `d` is the least level from which all keys are exhausted. The levels above `d - 1` keep their
keys, the key at level `d - 1` signs once, and the levels from `d` on have new keys with the same parameter sets, which
sign once. So a tree is kept with a leaf number that does not fall, or dropped when it is exhausted. -/
theorem sign_state {sk : PrivateKey L} {msg random C hm S next} (h : sign sk msg random C hm = some (S, next)) :
    have := sk.levels
    next.pub[0] = sk.pub[0] ∧ ∃ d, 1 ≤ d ∧ d ≤ L ∧ ∀ i : Fin L,
      (i + 1 < d → next.prv[i] = sk.prv[i]) ∧ (i + 1 = d → sk.prv[i].Next next.prv[i]) ∧
      (d ≤ i → sk.prv[i].Exhausted ∧ ∃ prv, sk.prv[i].Gives (random i) prv ∧ prv.Next next.prv[i]) := by
  intro _
  simp only [sign_eq, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨d, hd, s, hs, ⟨S', last⟩, hS, -, rfl⟩ := h
  obtain ⟨r, e⟩ := renewed d.2.2 hs
  refine ⟨e, d, d.2.1, d.2.2, fun ⟨i, hi⟩ => ?_⟩
  obtain ⟨prv, a, b⟩ := r i hi hi
  have := (lms_signature_eq_some hS).1
  have := (while_eq_some hd).2.2 i
  have := d.2
  simp only [Fin.getElem_fin] at *
  refine ⟨by grind, by grind, fun h => ⟨by grind, prv, by grind, by grind⟩⟩

/-- 6: the parameter sets of a level do not change. -/
theorem sign_levels {sk : PrivateKey L} {msg random C hm S next} (h : sign sk msg random C hm = some (S, next))
    (i : Fin L) : next.prv[i].toLevel = sk.prv[i].toLevel := by
  obtain ⟨-, d, -, -, h⟩ := sign_state h
  obtain ⟨a, b, c⟩ := h i
  rcases Nat.lt_trichotomy (i + 1) d with h | h | h
  · rw [a h]
  · exact (b h).same.1
  · obtain ⟨-, _, g, e⟩ := c (by omega); rw [e.same.1, g.fresh.1]

theorem sign_permittedLevels {sk : PrivateKey L} {msg random C hm S next}
    (h : sign sk msg random C hm = some (S, next)) :
    PermittedLevels (sk.prv.map (·.toLevel)) (next.prv.map (·.toLevel)) := by
  rw [show next.prv.map (·.toLevel) = sk.prv.map (·.toLevel) by ext1 i hi; simpa using sign_levels h ⟨i, hi⟩]
  exact fun _ => ⟨rfl, rfl⟩

private theorem renew_some {sk : PrivateKey L} {d P random C hd} (hL : d ≤ L) (hC : ∀ i n, (C i n).isSome)
    (hr : ∀ i, (generate (P i) (random i)).isSome) (h : ¬sk.prv[d - 1].Exhausted) :
    ∃ s, renew sk d P random C hd = some s ∧ ¬s.prv[L - 1].Exhausted := by
  have ⟨s, hs, h'⟩ := foldlM_between (a := d) (b := L - 1) (s := sk)
    (fun k o => ∃ s, o = some s ∧ ∀ _ : k - 1 < L, ¬s.prv[k - 1].Exhausted)
    (fun s i => s.update i (P ⟨i, by omega⟩) (random ⟨i, by omega⟩) (C (i - 1))) (by omega)
    ⟨_, rfl, fun _ => h⟩ (by
      rintro k hk _ ⟨s, rfl, h⟩
      obtain ⟨⟨prv, pub⟩, g⟩ := Option.isSome_iff_exists.1 (hr ⟨k, by omega⟩)
      obtain ⟨⟨S, next⟩, e⟩ := Option.isSome_iff_exists.1 ((isSome_lms_signature (msg := pub)
        (hm := by have := @LMS.bounds (P ⟨k, by omega⟩).lms; bound)).2 ⟨h (by omega), hC (k - 1) _⟩)
      refine ⟨_, by simp only [PrivateKey.update, g, e, Option.bind_eq_bind, Option.bind_some]; rfl, fun _ => ?_⟩
      have := (generate_eq_some g).1.fresh.2
      have := Nat.two_pow_pos prv.h
      simp only [Prv.Exhausted]; grind)
  exact ⟨s, hs, h' (by omega)⟩

/-- If all draws succeed, so does Algorithm 7. -/
theorem isSome_generateKeyPair (P : Vector Level L) (random C hL) (hC : ∀ i n, (C i n).isSome)
    (hr : ∀ i : Fin L, (generate P[i] (random i)).isSome) : (generateKeyPair P random C hL).isSome := by
  obtain ⟨⟨prv, pub⟩, g⟩ := Option.isSome_iff_exists.1 (hr ⟨0, by omega⟩)
  have := (generate_eq_some g).1.fresh.2
  have := Nat.two_pow_pos prv.h
  obtain ⟨s, hs, -⟩ := renew_some (sk := ⟨.replicate L prv, .replicate L pub, .replicate (L - 1) [], hL⟩)
    (hd := Nat.le_refl 1) hL.1 hC hr (by simp [Prv.Exhausted]; omega)
  simp only [Fin.getElem_fin] at g hs
  simp [generateKeyPair_eq, g, hs]

/-- If all draws succeed, signing fails if and only if every level is exhausted. -/
theorem isSome_sign (sk : PrivateKey L) (msg random C hm) (hC : ∀ i n, (C i n).isSome)
    (hr : ∀ i : Fin L, (generate sk.prv[i].toLevel (random i)).isSome) :
    (sign sk msg random C hm).isSome ↔ ¬∀ i : Fin L, sk.prv[i].Exhausted := by
  have := sk.levels
  rw [sign_eq]
  cases hd : sign.while sk.prv L (by omega) with
  | none => simpa using fun i : Fin L => while_eq_none.1 hd i i.isLt
  | some d =>
    have ⟨_, h, _⟩ := while_eq_some hd
    have ⟨s, hs, h'⟩ := renew_some (hd := d.2.1) d.2.2 hC hr h
    simp only [Option.bind_some, hs, Option.isSome_map, isSome_lms_signature, hC]
    exact iff_of_true ⟨h', trivial⟩ fun all => h (all ⟨_, by omega⟩)

/-- The number of signatures that the keys of level `k - 1` have made, the replaced ones included. -/
def count (prv : Vector Prv L) : Nat → Int
  | 0 => 1
  | k + 1 => if h : k < L then (count prv k - 1) * 2 ^ prv[k].h + prv[k].q else 0

/-- The number of signatures that the keys of level `k - 1` can make. -/
def capacity (prv : Vector Prv L) : Nat → Int
  | 0 => 1
  | k + 1 => if h : k < L then capacity prv k * 2 ^ prv[k].h else 0

theorem count_generateKeyPair {P : Vector Level L} {random C hL pub sk}
    (h : generateKeyPair P random C hL = some (pub, sk)) : count sk.prv L = 0 := by
  have h := (generateKeyPair_state h).2
  have (k : Nat) (hk : k ≤ L) : count sk.prv k = if k < L then 1 else 0 := by
    induction k with
    | zero => simp [count]; omega
    | succ k ih =>
      obtain ⟨prv, g, -, e⟩ := h ⟨k, hk⟩
      have := g.fresh.2
      have := @Prv.Next.same prv sk.prv[k]
      simp only [count, show k < L from hk, ↓reduceDIte, ↓reduceIte, ih (by omega), Fin.getElem_fin] at *
      grind
  simpa using this L (Nat.le_refl L)

theorem count_sign {sk : PrivateKey L} {msg random C hm S next} (h : sign sk msg random C hm = some (S, next)) :
    count next.prv L = count sk.prv L + 1 ∧ capacity next.prv L = capacity sk.prv L := by
  have e (i : Nat) (hi : i < L) : next.prv[i].h = sk.prv[i].h := congrArg (·.lms.h) (sign_levels h ⟨i, hi⟩)
  obtain ⟨-, d, _, _, h⟩ := sign_state h
  have (k : Nat) (hk : k ≤ L) : count next.prv k = count sk.prv k + (if k < d then 0 else 1) ∧
      capacity next.prv k = capacity sk.prv k := by
    induction k with
    | zero => simp [count, capacity]; omega
    | succ k ih =>
      obtain ⟨a, b, c⟩ := h ⟨k, hk⟩
      obtain ⟨ih, ih'⟩ := ih (by omega)
      simp only [count, capacity, show k < L from hk, ↓reduceDIte, e, ih, ih', Fin.getElem_fin, and_true] at *
      rcases Nat.lt_trichotomy (k + 1) d with h | h | h
      · grind
      · have := (b h).same.2.2.1; grind
      · obtain ⟨x, _, g, y⟩ := c (by omega)
        rw [y.same.2.2.1, g.fresh.2, x]; grind
  grind

/-- A key is exhausted when it has made as many signatures as the product of the numbers of leaves. -/
theorem count_eq_capacity (prv : Vector Prv L) :
    count prv L ≤ capacity prv L ∧ (count prv L = capacity prv L ↔ ∀ i : Fin L, prv[i].Exhausted) := by
  have (k : Nat) (hk : k ≤ L) : count prv k ≤ capacity prv k ∧
      (count prv k = capacity prv k ↔ ∀ i (_ : i < k), prv[i].Exhausted) := by
    induction k with
    | zero => simp [count, capacity]
    | succ k ih =>
      obtain ⟨a, b⟩ := ih (by omega)
      have hq : (prv[k].q : Int) ≤ 2 ^ prv[k].h := by exact_mod_cast Nat.le_of_lt_succ (Fin.isLt _)
      have hp : (0 : Int) < 2 ^ prv[k].h := Int.pow_pos (by omega)
      have hx : prv[k].Exhausted ↔ (prv[k].q : Int) = 2 ^ prv[k].h := by unfold Prv.Exhausted; norm_cast
      have := Int.mul_le_mul_of_nonneg_right a (Int.le_of_lt hp)
      have := @Int.eq_of_mul_eq_mul_right _ (count prv k) (capacity prv k) (Int.ne_of_gt hp)
      simp only [count, capacity, show k < L from hk, ↓reduceDIte, Nat.forall_lt_succ_right', ← b, hx, Int.sub_mul]
      grind
  simpa [Fin.forall_iff] using this L (Nat.le_refl L)

/-- The numbers of leaves multiply, so that the heights add. -/
theorem capacity_eq (prv : Vector Prv L) : capacity prv L = 2 ^ (prv.toList.map Prv.h).sum := by
  have (k : Nat) (hk : k ≤ L) : capacity prv k = 2 ^ ((prv.toList.take k).map Prv.h).sum := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.take_succ_eq_append_getElem (by simpa)]
      simp [capacity, show k < L from hk, ih (by omega), Int.pow_add]
  simpa [List.take_of_length_le] using this L (Nat.le_refl L)

/-! ## Correctness -/

variable (table1 : List LMOTS.ParameterSet) (table2 : List LMS.ParameterSet)

/-- The verifier's tables give these parameter sets for their typecodes. -/
def Level.Registered (P : Level) : Prop :=
  table1.find? (·.type = P.ots.type) = some P.ots ∧ table2.find? (·.type = P.lms.type) = some P.lms

def Prv.Sound (prv : Prv) : Prop :=
  prv.Registered table1 table2 ∧ @LMS.PrivateKey.Identified prv.lms prv.ots prv.key

def Level.sigSize (P : Level) : Nat := 12 + P.ots.n * (P.ots.p + 1) + P.lms.m * P.lms.h

/-- `sig` is a valid signature by `prv` of the right length, and the parser finds its end. -/
def Prv.Signed (prv : Prv) (sig msg : Bytes) (hm : msg.length < limit) : Prop :=
  LMS.verify table1 table2 prv.publicKey sig msg hm = VALID ∧ sig.length = prv.sigSize ∧
    ∀ rest, parseSignature table1 table2 (sig ++ rest) = some (sig, rest)

/-- Below level `k`, `pub[i]` is the public key of `prv[i]`, and `sig[i]` signs `pub[i+1]`. -/
def PrivateKey.Consistent (sk : PrivateKey L) (k : Nat := L) : Prop :=
  ∀ i (_ : i < L), i < k → sk.prv[i].Sound table1 table2 ∧ sk.pub[i] = sk.prv[i].publicKey ∧
    ∀ _ : i + 1 < L, i + 1 < k →
      sk.prv[i].Signed table1 table2 sk.sig[i] sk.prv[i + 1].publicKey (Prv.length_publicKey _)

variable {table1 table2}

theorem signed {msg prv C hm S next} (h : prv.Sound table1 table2)
    (hS : lms_signature msg prv C hm = some (S, next)) : next.Signed table1 table2 S msg hm ∧ next.Sound table1 table2 := by
  have hS' := lms_signature_eq_some hS; clear hS
  obtain ⟨⟨hq, rfl⟩, S, key, hS, rfl⟩ := hS'
  obtain ⟨⟨P, O⟩, sk⟩ := prv
  refine ⟨⟨LMS.verify_sign h.1.1 h.1.2 h.2 hS, by simp [Level.sigSize], fun rest => ?_⟩, h⟩
  obtain ⟨_, ots, hots, e, -⟩ := LMS.sign_eq_some.1 hS
  have e₀ : ots.toList.take 4 = u32str O.type O.type.isLt := by
    cases hC : C n with
    | none => simp [hC, LMOTS.sign] at hots
    | some C => rw [hC, LMOTS.sign_eq] at hots; obtain rfl := Option.some.inj hots; cut
  have e₁ (h) : bytes (S.toList ++ rest) 4 7 h = u32str O.type O.type.isLt :=
    first_eq (by rw [e]; cut; rw [List.take_append_of_le_length (by simp), e₀])
  have e₂ (h) : bytes (S.toList ++ rest) (8 + n * (p + 1)) (11 + n * (p + 1)) h = u32str P.type P.type.isLt :=
    first_eq (by rw [e]; cut; rw [show _ - _ = 0 by omega]; cut)
  unfold parseSignature
  simp only [e₁, strTou32_u32str, show table1.find? _ = some O from h.1.1, Option.bind_eq_bind, Option.bind_some]
  simp only [e₂, strTou32_u32str, show table2.find? _ = some P from h.1.2, Option.bind_some]
  rw [dif_no (by simp; omega), dif_no (by simp; omega), dif_no (by simp)]
  cut; rfl

theorem parsePublicKey_append {prv : Prv} (h : prv.Registered table1 table2) (rest) :
    parsePublicKey table2 (prv.publicKey ++ rest) = some (⟨prv.publicKey, prv.length_publicKey⟩, rest) := by
  obtain ⟨⟨P, O⟩, sk⟩ := prv
  have e (h) : first 4 ((LMS.publicKey sk).toList ++ rest) h = u32str P.type P.type.isLt :=
    first_eq (by unfold LMS.publicKey; cut)
  unfold parsePublicKey Prv.publicKey
  simp only [e, strTou32_u32str, show table2.find? _ = some P from h.2, Option.bind_eq_bind, Option.bind_some]
  rw [dif_no (by simp; omega), dif_no (by simp)]
  cut; rfl

theorem Level.Gives.sound {P : Level} {random prv} (g : P.Gives random prv) (h : P.Registered table1 table2) :
    prv.Sound table1 table2 := by
  obtain ⟨key, g, rfl⟩ := g
  exact ⟨h, ((@LMS.generatePrivateKey_eq_some P.lms P.ots _ _).1 g).2.2.1⟩

private theorem consistent_renew {sk : PrivateKey L} {d P random C hd sk'} (hL : d ≤ L)
    (hP : ∀ i, (P i).Registered table1 table2) (hsk : sk.Consistent table1 table2 d)
    (h : renew sk d P random C hd = some sk') : sk'.Consistent table1 table2 := by
  have := foldlM_between (a := d) (b := L - 1) (s := sk)
    (fun k o => ∀ s, o = some s → s.Consistent table1 table2 k) _ (by omega) (by rintro _ ⟨⟩; exact hsk) ?_ _ h
  · rwa [show L - 1 + 1 = L by omega] at this
  · intro k hk o ih s' hs
    obtain ⟨s, rfl, hu⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨prv, S, next, g, hS, rfl⟩ := update_eq_some hu
    have ih := ih s rfl
    have ⟨a, b⟩ := signed (ih (k - 1) (by omega) (by omega)).1 hS
    have ⟨c, e, _⟩ := (lms_signature_eq_some hS).1.same
    have := g.sound (hP _)
    intro i hi hik
    have := ih i hi
    simp only [Prv.Signed, Vector.getElem_set] at *
    grind

/-- Algorithm 7 gives a consistent key. -/
theorem consistent_generateKeyPair {P : Vector Level L} {random C hL pub sk}
    (hP : ∀ i : Fin L, P[i].Registered table1 table2) (h : generateKeyPair P random C hL = some (pub, sk)) :
    sk.Consistent table1 table2 := by
  simp only [generateKeyPair_eq, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨prv₀, pub₀⟩, h₀, _, h, rfl, rfl⟩ := h
  obtain ⟨g, e⟩ := generate_eq_some h₀
  exact consistent_renew hL.1 hP (fun i _ _ => ⟨by simpa using g.sound (hP ⟨0, by omega⟩), by simpa, by omega⟩) h

private theorem forIn_parse {α β : Type} (flat : β → Bytes) (f : α → Option Bool × Bytes × List β → Id _) (is : List α)
    (l acc : List β) (rest) (hl : is.length = l.length)
    (hf : ∀ x ∈ l, ∀ i rest acc, f i (none, flat x ++ rest, acc) = pure (.yield (none, rest, acc ++ [x]))) :
    forIn is (none, (l.map flat).flatten ++ rest, acc) f = pure (none, rest, acc ++ l) := by
  induction l generalizing is acc with
  | nil => simp_all
  | cons x l ih => cases is with
    | nil => simp at hl
    | cons i is => simp [hf x, ih is _ (by simpa using hl) fun y hy => hf y (by simp [hy])]

private theorem forIn_check {β : Type} {k : Nat} (f : β → Option Bool × Bytes → Id _) (x : Fin k → β)
    (key : (i : Nat) → i ≤ k → Bytes)
    (hf : ∀ i : Fin k, f (x i) (none, key i (by omega)) = pure (.yield (none, key (i + 1) i.isLt))) :
    forIn (List.ofFn x) (none, key 0 (by omega)) f = pure (none, key k (by omega)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := hf 0
    simp only [Fin.val_zero] at this
    rw [List.ofFn_succ, List.forIn_cons, this]
    exact ih _ (fun i h => key (i + 1) (by omega)) fun i => hf i.succ

/-- Algorithm 8 keeps the key consistent, and the signature is valid under the public key. Its length is the sum
behind Table 3. -/
theorem verify_sign {sk : PrivateKey L} {msg random C hm S next} (hsk : sk.Consistent table1 table2)
    (h : sign sk msg random C hm = some (S, next)) : have := sk.levels
    verify table1 table2 (u32str L ++ sk.pub[0]) S msg hm = VALID ∧ next.Consistent table1 table2 ∧
      S.length = 4 + (List.ofFn fun i : Fin (L - 1) => sk.prv[i].sigSize + (24 + sk.prv[i.val + 1].lms.m)).sum +
        sk.prv[L - 1].sigSize := by
  intro hL
  have same := sign_levels h
  have e₀ := (sign_state h).1
  simp only [sign_eq, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨d, hd, s, hs, ⟨S', last⟩, hS, rfl, rfl⟩ := h
  have hs := consistent_renew d.2.2 (fun i => (hsk i i.isLt i.isLt).1.1) (fun i hi _ => by
    have := hsk i hi hi; grind) hs
  have ⟨a, b⟩ := signed (hs (L - 1) (by omega) (by omega)).1 hS
  have ⟨c, e, _⟩ := (lms_signature_eq_some hS).1.same
  have pub (i) (hi : i < L) := (hs i hi hi).2.1
  have sig (i : Fin (L - 1)) := (hs i (by omega) (by omega)).2.2 (by omega) (by omega)
  refine ⟨?_, fun i hi _ => ?_, ?_⟩
  · let l := List.ofFn fun i : Fin (L - 1) =>
      (s.sig[i], (⟨s.prv[i.val + 1].publicKey, Prv.length_publicKey _⟩ : {pub : Bytes // pub.length < limit}))
    have e₁ (R h' h) : first 4 ((u32str L h').toList ++ R) h = u32str L h' := first_eq (by cut)
    have e₂ (R h' h) : first 4 ((u32str (L - 1) h').toList ++ R) h = u32str (L - 1) h' := first_eq (by cut)
    have e₃ : (List.ofFn fun i : Fin (L - 1) => s.sig[i] ++ s.pub[i.val + 1]) = l.map fun x => x.1 ++ x.2.val := by
      simp [l, pub, Function.comp_def]
    unfold verify
    rw [dif_no (by simp)]
    simp only [List.append_assoc, e₁, e₂, e₃, strTou32_u32str]
    rw [if_no (by simp [Fin.lt_def]; omega)]
    cut
    rw [forIn_parse _ _ _ l _ _ (by simp [l, e₂]) (by
      simp only [l, List.mem_ofFn]
      rintro _ ⟨i, rfl⟩ _ rest acc
      simp [(sig i).2.2, parsePublicKey_append (hs (i + 1) (by omega) (by omega)).1.1])]
    have := a.2.2 []
    simp only [List.append_nil] at this
    simp only [pure_bind, this, List.nil_append, ← e₀, pub, l]
    rw [forIn_check _ _ (fun i _ => s.prv[i].publicKey) fun i => by simp [(sig i).1]]
    simpa [e] using a.1
  · have := hs i hi hi
    simp only [Prv.Signed, Vector.getElem_set] at *
    grind
  · have size (i) (hi : i < L) : s.prv[i].toLevel = sk.prv[i].toLevel := by
      have := same ⟨i, hi⟩; simp only [Fin.getElem_fin, Vector.getElem_set] at this; grind
    simp only [List.length_append, Vector.length_toList, List.length_flatten, List.map_ofFn, a.2.1, c, size]
    congr 4; funext i
    simp [pub, (sig i).2.1, Prv.publicKey, size, congrArg (·.lms.m) (size (i + 1) (by omega))]

/-- The values of the private key for the public key `pub`, after `k` signatures. -/
inductive After (table1 table2) (pub : Bytes) : Nat → PrivateKey L → Prop
  | generate {P : Vector Level L} {random C hL pub' sk} : (∀ i : Fin L, P[i].Registered table1 table2) →
      generateKeyPair P random C hL = some (pub', sk) → pub = pub' → After table1 table2 pub 0 sk
  | sign {k sk msg random C hm S next} : After table1 table2 pub k sk → sign sk msg random C hm = some (S, next) →
      After table1 table2 pub (k + 1) next

/-- 2: every signature in the life of a key is valid, and there are at most as many as the product of the numbers
of leaves. -/
theorem After.valid {pub k} {sk : PrivateKey L} (h : After table1 table2 pub k sk) :
    count sk.prv L = k ∧ k ≤ capacity sk.prv L ∧ ∀ {msg random C hm S next},
      HSS.sign sk msg random C hm = some (S, next) → verify table1 table2 pub S msg hm = VALID := by
  have : count sk.prv L = k ∧ sk.Consistent table1 table2 ∧
      pub = u32str L (by have := sk.levels; omega) ++ sk.pub[0]'(by have := sk.levels; omega) := by
    induction h with
    | generate hP h e =>
      exact ⟨count_generateKeyPair h, consistent_generateKeyPair hP h, e.trans (generateKeyPair_state h).1⟩
    | sign _ h ih => exact ⟨by rw [(count_sign h).1, ih.1]; rfl, (verify_sign ih.2.1 h).2.1, (sign_state h).1 ▸ ih.2.2⟩
  exact ⟨this.1, this.1 ▸ (count_eq_capacity _).1, fun h => this.2.2 ▸ (verify_sign this.2.1 h).1⟩

/-- 2: if all draws succeed, the signing algorithm fails only after the last signature, and with the last signature
it gives no next value of the key. -/
theorem After.interface {pub k} {sk : PrivateKey L} (h : After table1 table2 pub k sk) (msg random C hm) :
    ((∀ i n, (C i n).isSome) → (∀ i : Fin L, (HSS.generate sk.prv[i].toLevel (random i)).isSome) →
      ((interface sk msg random C hm).isSome ↔ k < capacity sk.prv L)) ∧
    ∀ S next, interface sk msg random C hm = some (S, next) → verify table1 table2 pub S msg hm = VALID ∧
      (next = none ↔ k + 1 = capacity sk.prv L) ∧ ∀ sk' ∈ next, After table1 table2 pub (k + 1) sk' := by
  have ⟨count, le, valid⟩ := h.valid
  refine ⟨fun hC hr => ?_, fun S next e => ?_⟩
  · rw [HSS.interface, Option.bind_eq_bind, Option.isSome_bind]
    simp only [Option.pure_def, Option.isSome_some, Option.any_true]
    rw [isSome_sign sk msg random C hm hC hr, ← (count_eq_capacity _).2]; omega
  · simp only [HSS.interface, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at e
    obtain ⟨⟨_, sk'⟩, e, rfl, rfl⟩ := e
    have := count_sign e
    have all : (∀ prv ∈ sk'.prv, prv.Exhausted) ↔ k + 1 = capacity sk.prv L := by
      rw [← this.2, ← count, ← this.1, (count_eq_capacity _).2]
      simp only [Vector.mem_iff_getElem, Fin.forall_iff, Fin.getElem_fin]; grind
    exact ⟨valid e, by simp [all], fun _ h' => by simp at h'; exact h'.2 ▸ h.sign e⟩

/-- 6: for all registered parameter sets there is a key that makes `2 ^ h` signatures, where `h` is the sum of the
heights. -/
theorem After.exists {P : Vector Level L} (hP : ∀ i : Fin L, P[i].Registered table1 table2) (hL : 1 ≤ L ∧ L ≤ 8) :
    ∃ pub, ∀ k ≤ 2 ^ (P.toList.map (·.lms.h)).sum, ∃ sk : PrivateKey L, After table1 table2 pub k sk := by
  let random (P : Level) : P.Random := @LMS.pseudorandom P.lms P.ots (some 0) (some 0)
  have hr (P : Level) : (HSS.generate P (random P)).isSome := by
    obtain ⟨_, e, -⟩ := @LMS.generatePrivateKey_pseudorandom P.lms P.ots 0 0
    simp [HSS.generate, random, e]
  obtain ⟨⟨pub, sk⟩, e⟩ := Option.isSome_iff_exists.1
    (isSome_generateKeyPair P (fun _ => random _) (fun _ _ => some 0) hL (by simp) fun _ => hr _)
  suffices ∀ k ≤ 2 ^ (P.toList.map (·.lms.h)).sum, ∃ sk : PrivateKey L, After table1 table2 pub k sk ∧
      capacity sk.prv L = 2 ^ (P.toList.map (·.lms.h)).sum from ⟨pub, fun k hk => (this k hk).imp fun _ h => h.1⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨sk, .generate hP e rfl, (capacity_eq _).trans (congrArg (2 ^ List.sum ·) ?_)⟩
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    obtain ⟨prv, g, -, h⟩ := (generateKeyPair_state e).2 ⟨i, by simpa using hi⟩
    have := g.fresh.1
    have := @Prv.Next.same prv (sk.prv[i]'(by simpa using hi))
    simp only [List.getElem_map, Prv.h, Fin.getElem_fin] at *
    grind
  | succ k ih =>
    obtain ⟨sk, a, c⟩ := ih (by omega)
    obtain ⟨⟨S, next⟩, e⟩ := Option.isSome_iff_exists.1 ((isSome_sign sk [] (fun _ => random _) (fun _ _ => some 0)
      (by decide) (by simp) fun _ => hr _).2 (by rw [← (count_eq_capacity _).2, a.valid.1, c]; norm_cast; omega))
    exact ⟨next, a.sign e, (count_sign e).2.trans c⟩

/-- 6.2: the format of a signature, in which `sig[Nspk]` is the signature that took the key of the last level to its
next value. -/
theorem sign_format {sk : PrivateKey L} {msg random C hm S next} (h : sign sk msg random C hm = some (S, next)) :
    have := sk.levels
    ∃ prv sig, lms_signature msg prv (C (L - 1)) hm = some (sig, next.prv[L - 1]) ∧ S = u32str (L - 1) ++
      (List.ofFn fun i : Fin (L - 1) => next.sig[i] ++ next.pub[i.val + 1]).flatten ++ sig := by
  simp only [sign_eq, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨d, -, s, -, ⟨S', last⟩, hS, rfl, rfl⟩ := h
  exact ⟨_, _, by simpa using hS, rfl⟩

/-- Table 3: the size of a signature, from the parameter sets of the top level and of the levels below. -/
def SigSize (top : Level) : List Level → Nat
  | [] => 4 + top.sigSize
  | P :: lower => top.sigSize + (24 + P.lms.m) + SigSize P lower

theorem length_sign {sk : PrivateKey L} {msg random C hm S next} (hsk : sk.Consistent table1 table2)
    (h : sign sk msg random C hm = some (S, next)) {top lower} (e : sk.prv.toList.map (·.toLevel) = top :: lower) :
    S.length = SigSize top lower := by
  have sum (k : Nat) (f : Fin (k + 1) → Level) : SigSize (f 0) (List.ofFn fun i : Fin k => f i.succ) =
      4 + (List.ofFn fun i : Fin k => (f i.castSucc).sigSize + (24 + (f i.succ).lms.m)).sum + (f (.last k)).sigSize := by
    induction k with
    | zero => simp [SigSize]
    | succ k ih =>
      rw [List.ofFn_succ, SigSize, ih fun i => f i.succ, List.ofFn_succ, List.sum_cons]
      simp only [Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last, Nat.succ_eq_add_one]; omega
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by have := sk.levels; omega⟩
  rw [show sk.prv.toList.map _ = List.ofFn fun i : Fin (k + 1) => sk.prv[i].toLevel from
    List.ext_getElem (by simp) (by simp [-List.ofFn_succ]), List.ofFn_succ] at e
  obtain ⟨rfl, rfl⟩ := List.cons.inj e
  exact (verify_sign hsk h).2.2.trans (sum k (sk.prv[·].toLevel)).symm

end Standards.Rfc8554.HSS
