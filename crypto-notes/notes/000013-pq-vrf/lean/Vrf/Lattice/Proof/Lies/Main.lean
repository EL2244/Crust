import Vrf.Lattice.Statement.Lies
import Vrf.Lattice.Proof.Lies.Stray
import Vrf.Lattice.Proof.Unique.Main
import Vrf.Lattice.Proof.Bytes.Small
/-! # No output but that of Evaluate is accepted under a well-made key -/
noncomputable section
namespace Vrf.Lattice.UniqueProof
open Classical Common Common.Hop Vrf.Core Vrf.Qrom
variable {P : Params} {α : Type}

theorem lie_passes (hP : P.Sized) (h : Ties P) {g : Bytes → P.Stream} {seed x proof}
    (acc : eval g (verify P (keyAt g seed).pk x proof) ≠ none)
    (ne : eval g (verify P (keyAt g seed).pk x proof) ≠ some (eval g (evaluate P (keyAt g seed) x))) :
    eval g (check (unkeyed hP h) ((keyAt g seed).pk, x, proof)) := passes acc fun e => by
  obtain ⟨-, a, -, b⟩ := keyOf_ok hP.q_pos seed (g (xofIn P 1 (List.ofFn seed))) (sharedAt g)
    (g (xofIn P 2 (Head.make (sharedAt g) (Secrets.draw P (g (xofIn P 1 (List.ofFn seed))))).bytes))
  have r : rowsAt g (keyAt g seed).pk = (keyAt g seed).K7 := (congrArg (fun d => Binding.read P (g (xofIn P 2 d)) _) a).trans b
  refine ⟨(keyAt g seed).S, Secrets.draw_small P _, by rw [r]; rfl, fun t => ne ?_⟩
  rw [e, t]; simp only [evaluate, out, hash, eval_bind, eval_map, eval_call]; rfl
theorem mark_eq (P : Params) : mark P = marks P fun c => c.kind = .bind ∨ c.kind = .hash 1 := rfl
theorem expandSeed_mark (seed) : (expandSeed P seed).Calls (mark P) 1 := by
  rw [mark_eq]
  exact expandSeed_marks _ (m := 0) (s := 0) (b := 1) (fun _ => by simp [Asked.kind]) (by simp [Asked.kind]) fun _ => Bool.toNat_le _
theorem prove_mark {k : SecretKey P} (l : k.pk.length = P.offset 7) (rule x a) : (prove rule k x a).Calls (mark P) 4096 := by
  rw [mark_eq]
  exact prove_marks _ rule a (h0 := 0) (h1 := 1) (h3 := 0) l (by simp [Asked.kind]) (fun _ => Bool.toNat_le _)
    fun _ => by simp [Asked.kind]
theorem keygen_mark : (keygen P).Calls (mark P) 1 := fun seed => (expandSeed_mark seed).bind (b := 0) fun _ => trivial
theorem keygen_length : Leaves (fun k => k.2.pk.length = P.offset 7) (keygen P) := fun seed =>
  leaves_bind (p := expandSeed P seed) (leaves_expandSeed seed) (by rintro _ ⟨s, A, s7, rfl⟩; exact keyOf_length ..)
/-- The verdict on a key, the string offered for it, an input and a proof. -/
def lie (y : SecretKey P × Bytes × Input × Bytes) : Hashing P Prop := do
  let v ← verify P y.2.1 y.2.2.1 y.2.2.2; let o ← some <$> evaluate P y.1 y.2.2.1; pure (v ≠ none ∧ v ≠ o)
theorem lie_le (hP : P.Sized) (h : Ties P) {p : Hashing P _} {j q d n : ℕ} (cp : Counted all (mark P) j q d n p)
    (made : ∀ g, ∀ y ∈ (fixed g p).support, ∃ seed, y.1 = keyAt g seed ∧ y.2.1 = (keyAt g seed).pk) :
    (rom P).Pr (p >>= lie) ≤ work (j * q) d (n + 2) / 2 ^ P.T := by
  have := target_le (l := 1) hP (unkeyed hP h) cp lie (fun y => [y.2]) fun g y hy w => by
    have e := true_mem (noDraw_bind (verify_noDraw P _ _ _) fun _ => noDraw_bind (noDraw_map _ (evaluate_noDraw P _ _))
      fun _ => noDraw_pure _) w
    obtain ⟨k, pk, x, proof⟩ := y
    obtain ⟨seed, rfl, rfl⟩ := made g _ hy
    simp only [eval_bind, eval_pure, eval_map] at e
    exact ⟨_, List.mem_singleton_self _, lie_passes hP h e.1 e.2⟩
  rwa [Nat.cast_one, mul_one] at this
theorem noLiesAnySeed_of (hP : P.Sized) (h : Ties P) : NoLiesAnySeed P := fun A q d n cA => by
  have cp := ((closed _ _ _ _ _ _).2 _ _ _ _ ((enters _ _ _ _ A _ _ _ _ _ cA).1 () all (mark P) (fun _ => id) fun _ _ => rfl)).2.2.1
    _ (fun c => (fun k => (k, k.pk, c.2)) <$> expandSeed P c.1) 1 fun c => (expandSeed_mark c.1).map.law
  have := lie_le hP h cp fun g y hy => by
    rw [Math.fx_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨c, -, hy⟩ := hy
    obtain rfl : y = (keyAt g c.1, (keyAt g c.1).pk, c.2) := (PMF.mem_support_pure_iff ..).1 hy
    exact ⟨_, rfl, rfl⟩
  unfold lie at this
  simp only [LawfulMonad.bind_assoc, bind_map_left] at this
  convert this using 3 <;> push_cast <;> ring

/-! ## Honest parties -/
section
variable {Q G σ : Type} {R : Q → Type} {RG : G → Type} {o : Q → Bool} {a : G → Bool} {host : (x : Q) → σ → Prog G RG (R x × σ)}
  {I : σ → Prop}
theorem spends_of {p : Prog G RG α} {k n : ℕ} {S : α → Prop} (h : p.Calls a k) (l : Leaves S p) :
    Law.Spends a p (k + n) fun y m => S y ∧ n ≤ m := by
  induction p generalizing k with
  | ret b => exact ⟨l, Nat.le_add_left ..⟩
  | draw q f ih => exact fun b _ => ih b (h b) (l b)
  | ask x f ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => Nat.sub_add_comm h.1 ▸ ih r (h.2 r) (l r)⟩
theorem own_inv {w : ℕ} (hw : ∀ x s, I s → ¬ o x → (host x s).Calls a w) (keep : ∀ x s, I s → Leaves (I ·.2) (host x s))
    {p : Prog Q R α} {N : ℕ} (hp : Law.Calls (!o ·) p N) {s : σ} (hs : I s) : Law.Own o a host p s (w * N) := by
  induction p generalizing N s with
  | ret b => trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb) hs
  | ask x k ih =>
    by_cases hx : o x
    · exact (if_pos hx).mpr fun r => ih r (Law.calls_mono (hp.2 r) (Nat.sub_le ..)) hs
    · have h1 : 1 ≤ N := by simpa [hx] using hp.1
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [mul_add, mul_one]
      exact (if_neg hx).mpr ((spends_of (hw x s hs hx) (keep x s hs)).imp fun r n hn =>
        (ih r.1 (by simpa [hx] using hp.2 r.1) hn.1).mono hn.2)
theorem leaves_serve (keep : ∀ x s, I s → Leaves (I ·.2) (host x s)) (p : Prog Q R α) {s : σ} (hs : I s) :
    Leaves (I ·.2) (p.serve host s) := by
  induction p generalizing s with
  | ret b => exact hs
  | draw q k ih => exact fun b => ih b hs
  | ask x k ih => exact leaves_bind (keep x s hs) fun r hr => ih r.1 hr
theorem mem_fixed_each {g : Qrom.Table RG} {n : ℕ} {f : Fin n → Prog G RG α} {y} (h : y ∈ (fixed g (each n f)).support) (i) :
    y i ∈ (fixed g (f i)).support := by
  rw [Math.fx_each, ← Subgaussian.pi_eq_each, PMF.mem_support_iff, Subgaussian.pi_apply] at h
  exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ _)
theorem leaves_each {n : ℕ} {f : Fin n → Prog G RG α} {S : α → Prop} (h : ∀ i, Leaves S (f i)) :
    Leaves (fun y => ∀ i, S (y i)) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact leaves_bind (h 0) fun _ h0 => leaves_bind (ih fun i => h i.succ) fun _ hv => Fin.cases h0 hv
end

/-- The parties keep their keys. -/
theorem keeps {rule : Rule} (U : (scheme P rule).Users) (k : Fin U.n → Bytes × SecretKey P) (c) (s : ((scheme P rule).system U).State)
    (hs : s.1 = (fun i => (k i).1) ∧ s.2.1 = fun i => ((k i).2, (k i).2)) :
    Leaves (fun r => r.2.1 = (fun i => (k i).1) ∧ r.2.2.1 = fun i => ((k i).2, (k i).2)) (((scheme P rule).system U).host c s) := by
  rcases c with c | c | ⟨i, x, a⟩ | i | c
  · exact leaves_map _ fun _ => hs
  · exact leaves_map _ fun _ => hs
  · simp only [System.host, Functor.map_map]
    exact leaves_map _ fun _ => ⟨hs.1, by simp [hs.2]⟩
  · exact hs
theorem noLies_of (hP : P.Sized) (h : Ties P) (rule : Rule) : NoLies P rule := fun U A q d n N cA sends => by
  let S := (scheme P rule).system U
  let c : Quantum.Code S.Pub (Two _ S.Reply) _ Unit (fun _ => P.Stream) (SecretKey P × Bytes × Input × Bytes) :=
    ⟨S.State, (S.game (Scheme.lies U)).first, S.host, fun (a : Fin U.n × Input × Bytes) s => pure ((s.2.1 a.1).1, s.1 a.1, a.2)⟩
  have : Nonempty Input := ⟨⟨[], by norm_num⟩⟩
  have : Nonempty (SecretKey P) := ⟨keyAt (fun _ _ => 0) fun _ => 0⟩
  have first : c.first () = (fun k : Fin U.n → Bytes × SecretKey P => (fun i => (k i).1, fun i => (k i).1,
    fun i => ((k i).2, (k i).2), [])) <$> each U.n fun _ => keygen P := Functor.map_map ..
  have cp := (enters _ _ _ _ A _ _ _ _ _ cA).2 _ _ _ _ c all (mark P) 1 (U.n * 1) (4096 * N) 0 ()
    (fun | .inl x, s, _ => ⟨call x, ⟨rfl, Bool.toNat_le _, fun _ => trivial⟩, rfl⟩)
    (by
      rw [first]
      refine Law.spends_map.2 (Hop.spends_of (P := fun k : Fin U.n → Bytes × SecretKey P => Law.Own _ _ S.host
        (A.shadow fun i => (k i).1) (fun i => (k i).1, fun i => ((k i).2, (k i).2), []) (4096 * N))
        (Prog.Calls.each fun _ => keygen_mark).law ?_)
      refine bind_pure (each U.n fun _ => keygen P) ▸ leaves_bind (leaves_each fun _ => keygen_length) fun k hk =>
        own_inv ?_ (keeps U k) (sends _) ⟨rfl, rfl⟩
      · rintro (x | e | ⟨i, x, a⟩ | i | e) s hs hx
        · exact (hx rfl).elim
        · exact ((evaluate_total P _ _).calls _).map.map.mono (by norm_num)
        · refine .map (.map (.map ?_))
          rw [hs.2]
          exact prove_mark (hk i) rule x a
        · trivial)
    fun _ _ => trivial
  have := lie_le hP h cp fun g y hy => by
    rw [Quantum.Code.run, first, bind_map_left, Math.fx_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨k, hk, hy⟩ := hy
    rw [Math.fx_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨r, hr, hy⟩ := hy
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    have hs := leaves_fixed g (leaves_serve (keeps U k) _ ⟨rfl, rfl⟩) r hr
    have := mem_fixed_each hk r.1.1
    rw [keygen, Math.fx_bind, PMF.mem_support_bind_iff] at this
    obtain ⟨seed, -, this⟩ := this
    have ek : k r.1.1 = ((keyAt g seed).pk, keyAt g seed) := (PMF.mem_support_pure_iff ..).1 this
    exact ⟨seed, by simp only [hs.2, ek], by simp only [hs.1, ek]⟩
  have e : c.run A.shadow () >>= lie = (S.game (Scheme.lies U)).run A.shadow () :=
    (LawfulMonad.bind_assoc ..).trans (bind_congr fun _ => LawfulMonad.bind_assoc ..)
  rw [e] at this
  refine this.trans_eq ?_
  congr 2 <;> push_cast <;> ring
theorem noLiesAnySeed : ∀ P ∈ [cat1, cat3, cat5, tight], NoLiesAnySeed P := fun P h => noLiesAnySeed_of (sets P h).1 (ties P h)
theorem noLies : ∀ P ∈ [cat1, cat3, cat5, tight], ∀ rule, NoLies P rule := fun P h => noLies_of (sets P h).1 (ties P h)
end Vrf.Lattice.UniqueProof
