import Vrf.Vole.AesHide.Proof.Keep
import Vrf.Vole.AesHide.Proof.Clean
import Vrf.Vole.AesHide.Proof.Meet
import Vrf.Vole.AesHide.Proof.Pin
/-! # A new simulated proof keeps a state good, outside the named events -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} {σ : Type} (t : ℕ) (ω : Ω P) (s : P.St) (w : Bits P.S.Wit)

theorem run_fake (D : Log (V P)) (φ : Option (Made P) × Log (V P) → ℝ≥0∞) : mean (run (tab ω) (fake s w) D) φ =
    mean (unif (Drawn P)) fun x => ((faker P).found x.1).elim (φ (none, D)) fun y =>
      φ (some (made ω s w x y.1 y.2), trace (tab ω) (rest s w x y.1 y.2) ++ D) := by
  rw [fake]
  refine (mean_lawWith_sample_seq _ _ _ _ _).trans (mean_congr _ fun x _ => ?_)
  generalize (faker P).found x.1 = y
  rcases y with _ | y
  · exact mean_pure _ _
  · refine (congrArg (mean · φ) (run_noDraw (tab ω) (noDraw_map some (noDraw_rest s w x y.1 y.2)) D)).trans ((mean_pure _ _).trans ?_)
    exact congrArg φ (Prod.ext ((val_map _ some _).trans (congrArg some (val_rest ω s w x y.1 y.2)))
      (congrArg (· ++ D) (trace_map _ some _)))
theorem addr_inj (ok : P.Ok) : Injective fun j => num (addr P j) := fun j j' h => by
  have bl (i) : blocks P i < 2 ^ 31 := by
    have := ok.short; have := ok.weights; have := ok.depth i; have := ok.masks
    have : (P.dm + 4) * (P.G.n i + 1) ≤ 128 * 22 := Nat.mul_le_mul (by omega) (by omega)
    unfold blocks; omega
  have tr := ok.trees
  have lt (j) : addr P j < 2 ^ 128 := by
    rcases j with ⟨i, n⟩ | ⟨i, n⟩ | ⟨e, b⟩
    · have := i.2; have := n.2; have := ok.depth i; simp only [addr, nodeAt]; omega
    · have := i.2; have := n.2; have := bl i; simp only [addr, leafAt]; omega
    · have := b.2; have := ok.few e; simp only [addr, labelAt]; omega
  have e := num_inj (lt j) (lt j') h
  rcases j with ⟨i, n⟩ | ⟨i, n⟩ | ⟨a, b⟩ <;> rcases j' with ⟨i', n'⟩ | ⟨i', n'⟩ | ⟨a', b'⟩ <;>
    simp only [addr, nodeAt, leafAt, labelAt] at e
  · have := n.2; have := n'.2; have := ok.depth i; have := ok.depth i'
    obtain rfl : i = i' := Fin.ext (by omega)
    obtain rfl : n = n' := Fin.ext (by omega)
    rfl
  · have := i.2; have := n.2; have := ok.depth i; omega
  · have := i.2; have := n.2; have := ok.depth i; omega
  · have := i'.2; have := n'.2; have := ok.depth i'; omega
  · have := n.2; have := n'.2; have := bl i; have := bl i'
    obtain rfl : i = i' := Fin.ext (by omega)
    obtain rfl : n = n' := Fin.ext (by omega)
    rfl
  · have := b'.2; have := ok.few a'; omega
  · have := i'.2; have := n'.2; have := ok.depth i'; omega
  · have := b.2; have := ok.few a; omega
  · have := b.2; have := b'.2
    obtain rfl : a = a' := ok.eno (by omega)
    obtain rfl : b = b' := Fin.ext (by omega)
    rfl
variable (x : Drawn P) (i : Fin (2 ^ 32)) (c : P.G.Chal)
theorem valid_made (ok : P.Ok) (f : (faker P).found x.1 = some (i, c)) : (made ω s w x i c).Valid :=
  ⟨f, (made_later ω s w x i c).2.2.1, made_note ω s w x i c, fun j j' h => by
    rw [made_key, made_key] at h; exact addr_inj ok ((ω.2.2 _).injective h)⟩
variable {t ω s w x i c} {u : State P σ} {D : Log (V P)}
theorem new_salt (h : Good u D) (f : u.made.find? (fun y => decide (y.1 = s)) = none) :
    s ∉ u.b.proved ∧ (s ∉ u.b.salted → ∀ e ∈ D, e.1 ≠ .inl (.salt s)) := by
  have n : ¬ ∃ y ∈ u.made, y.1 = s := fun ⟨y, hy, e⟩ => by simpa [e] using List.find?_eq_none.1 f y hy
  exact ⟨fun p => n (h.proved s p), fun a e he es => (h.salts e he s es).elim a n⟩
variable {two : Bool}
theorem not_seen {T A B : Log (V P)} {e d} (l : ¬ Lucky (HitB two) D T) (eq : T = A ++ e :: (B ++ D)) (hd : digest e = some d)
    (new : ∀ e' ∈ B ++ D, e'.1 ≠ e.1) (t : two = true → third e.1 = false := by exact fun _ => rfl) : ¬ Seen (B ++ D) d :=
  fun x => l ⟨A, e, _, eq, List.suffix_append _ _, t, new, d, hd, x⟩
theorem unseen_salt (h : Good u D) (f : u.made.find? (fun y => decide (y.1 = s)) = none) (ns : s ∉ u.b.salted)
    (l : ¬ Lucky (HitB two) D (trace (tab ω) (rest s w x i c) ++ D)) : ¬ Seen D (made ω s w x i c).σ := by
  obtain ⟨A, T₁, T₂, T₃, h₁, h₂, d, y, a, b, β, a', a0, e, -⟩ := trace_rest ω s w x i c
  exact not_seen (B := []) (e := ⟨.inl (.salt s), _⟩) l (A := T₃ ++ _ :: (T₂ ++ _ :: (T₁ ++ _ :: A)))
    (by rw [e]; simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl) rfl ((new_salt h f).2 ns)
theorem seen_first {B : Log (V P)} {e} (he : e ∈ B) {k d y a b} (x : e.1 = .inl (.first k d y a b)) : Seen B k := by
  obtain ⟨z, v⟩ := e; obtain rfl : z = _ := x; exact ⟨_, he, .head _⟩
theorem seen_third {B : Log (V P)} {e} (he : e ∈ B) {k a b} (x : e.1 = .inl (.third k a b)) : Seen B k := by
  obtain ⟨z, v⟩ := e; obtain rfl : z = _ := x; exact ⟨_, he, .head _⟩
theorem seen_delta {B : Log (V P)} {e} (he : e ∈ B) {k i} (x : e.1 = .inl (.delta k i)) : Seen B k := by
  obtain ⟨z, v⟩ := e; obtain rfl : z = _ := x; exact ⟨_, he, .head _⟩
theorem Under.ne {k} {z : Z P} (h : Under k z) (y) : z ≠ .inl y := by
  rintro rfl; rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
theorem Under.hi {k k'} {z : Z P} (h : Under k z) (h' : Hi k' z) : k = k' := by
  obtain ⟨_, rfl⟩ := h'; rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h; rfl
theorem keep_new (ok : P.Ok) (pin : Pinned two ω) (h : Good u D) (f : u.made.find? (fun y => decide (y.1 = s)) = none)
    (fd : (faker P).found x.1 = some (i, c)) (l : ¬ Lucky (HitB two) D (trace (tab ω) (rest s w x i c) ++ D))
    (al : ¬ ∃ e ∈ D, ∃ h β, e.1 = .inl (.second h x.2.2.2.2.2.1 β)) (me : ¬ ∃ m' ∈ u.ms, Meets (made ω s w x i c) m') :
    ∀ r ∈ (run (tab ω) ((u.add s (some (made ω s w x i c))).check t s w (some (made ω s w x i c).π))
      (trace (tab ω) (rest s w x i c) ++ D)).support, ¬ r.1.2.b.stale →
      Good r.1.2 r.2 ∧ r.1.2.ms = made ω s w x i c :: u.ms ∧ r.2.length ≤ D.length + 3 * nvHide P := by
  intro r hr st
  have ns : s ∉ u.b.salted := fun a => st ((check_stale t _ _ s w _ _ r hr).2 (.inr ⟨a, (new_salt h f).1⟩))
  have sσ := unseen_salt h f ns l
  have va := valid_made ω s w x i c ok fd
  have len := length_trace (tab ω) (cost_rest_any s w x i c).2.law
  have ms_s : (made ω s w x i c).s = s := rfl
  have ms_w : (made ω s w x i c).w = w := rfl
  have σe : (made ω s w x i c).σ = tab ω (.inl (.salt s)) := rfl
  obtain ⟨A, T₁, T₂, T₃, h₁, h₂, d, y, a, b, β, a', a0, e, p₁, p₂, pA, p₃, eh, e0⟩ := trace_rest' ω s w x i c
  generalize made ω s w x i c = m at *
  generalize trace (tab ω) (rest s w x i c) = T at *
  have rc := under_recover (tab ω) m.σ m.π
  -- the kinds of calls before each link
  have kA : ∀ e ∈ A ++ [⟨.inl (.salt s), m.σ⟩], (∃ x, e.1 = .inl (.lane x)) ∨ Under m.σ e.1 ∨ e.1 = .inl (.salt s) := fun e he =>
    (List.mem_append.1 he).elim (fun he => (pA e he).imp_right fun x => .inl (rc e x)) fun he => by
      rw [List.mem_singleton.1 he]; exact .inr (.inr rfl)
  generalize eA : A ++ [(⟨.inl (.salt s), m.σ⟩ : Σ z, V P z)] = A' at e kA
  have nA : ∀ e ∈ A', ∀ z, e.1 = .inl z → (∃ x, z = .lane x) ∨ z = .salt s := fun e he z ez =>
    (kA e he).elim (fun ⟨x, q⟩ => .inl ⟨x, Sum.inl.inj (ez.symm.trans q)⟩) fun q => q.elim (fun q => (q.ne z ez).elim)
      fun q => .inr (Sum.inl.inj (ez.symm.trans q))
  have s₁ : ¬ Seen (A' ++ D) h₁ := not_seen (e := ⟨.inl (.first m.σ d y a b), h₁⟩) l (A := T₃ ++ _ :: (T₂ ++ _ :: T₁))
    (by rw [e]; simp only [List.append_assoc, List.cons_append]; rfl) rfl fun e he q => (List.mem_append.1 he).elim
      (fun he => by rcases nA e he _ q with ⟨_, q⟩ | q <;> cases q) fun he => sσ (seen_first he q)
  generalize e₁ : T₁ ++ (⟨.inl (.first m.σ d y a b), h₁⟩ : Σ z, V P z) :: A' = B₁ at e
  have n₁ : ∀ e ∈ B₁, ∀ z, e.1 = .inl z → z = .first m.σ d y a b ∨ (∃ x, z = .lane x) ∨ z = .salt s := fun e he z ez => by
    rw [← e₁, List.mem_append, List.mem_cons] at he
    rcases he with he | rfl | he
    exacts [(Under.ne (.inr (p₁ e he)) z ez).elim, .inl (Sum.inl.inj ez).symm, .inr (nA e he z ez)]
  have s₂ : ¬ Seen (B₁ ++ D) h₂ := not_seen (e := ⟨.inl (.second h₁ x.2.2.2.2.2.1 β), h₂⟩) l (A := T₃ ++ _ :: T₂)
    (by rw [e]; simp only [List.append_assoc, List.cons_append]; rfl) rfl fun e he q => (List.mem_append.1 he).elim
      (fun he => by rcases n₁ e he _ q with q | ⟨_, q⟩ | q <;> cases q) fun he => al ⟨e, he, _, _, q⟩
  generalize e₂ : T₂ ++ (⟨.inl (.second h₁ x.2.2.2.2.2.1 β), h₂⟩ : Σ z, V P z) :: B₁ = B₂ at e
  have n₂ : ∀ e ∈ B₂, ∀ z, e.1 = .inl z →
      z = .second h₁ x.2.2.2.2.2.1 β ∨ z = .first m.σ d y a b ∨ (∃ x, z = .lane x) ∨ z = .salt s := fun e he z ez => by
    rw [← e₂, List.mem_append, List.mem_cons] at he
    rcases he with he | rfl | he
    exacts [(Under.ne (.inr (p₂ e he)) z ez).elim, .inl (Sum.inl.inj ez).symm, .inr (n₁ e he z ez)]
  have inA : ∀ e ∈ A', e ∈ B₂ := fun e he => by rw [← e₂, ← e₁]; simp [he]
  obtain ⟨B, s₃, inB, outB⟩ : ∃ B, ¬ Seen (B ++ D) m.h ∧ (∀ e ∈ A', e ∈ B) ∧
      ∀ e ∈ B₂, e ∈ B ∨ e.1 = .inl (.second h₁ x.2.2.2.2.2.1 β) := by
    cases two
    · exact ⟨B₂, not_seen (e := ⟨.inl (.third h₂ a' a0), m.h⟩) l (A := T₃)
        (by rw [e]; simp only [List.append_assoc, List.cons_append]) rfl (fun e he q => (List.mem_append.1 he).elim
        (fun he => by rcases n₂ e he _ q with q | q | ⟨_, q⟩ | q <;> cases q)
        fun he => s₂ ((seen_third he q).mono fun _ => List.mem_append_right _)) nofun, inA, fun _ => .inl⟩
    · refine ⟨B₁, (eh.trans ((pin rfl).2 ..)).symm ▸ s₂, fun e he => by rw [← e₁]; simp [he], fun e he => ?_⟩
      rw [← e₂, e0 (pin rfl).1] at he
      exact (List.mem_cons.1 he).symm.imp_right fun q => by rw [q]
  have salt : (⟨.inl (.salt s), m.σ⟩ : Σ z, V P z) ∈ A' := by rw [← eA]; simp
  have σh : m.σ ≠ m.h := fun q => s₃ ⟨_, List.mem_append_left _ (inB _ salt), q ▸ .head _⟩
  have old : ∀ m' ∈ u.ms, m.σ ≠ m'.h ∧ h₁ ≠ m'.h ∧ h₂ ≠ m'.h ∧ m.h ≠ m'.h := fun m' hm =>
    have q := (h.seen m' hm).1
    ⟨fun e => sσ (e ▸ q), fun e => s₁ (e ▸ q.mono fun _ => List.mem_append_right _),
      fun e => s₂ (e ▸ q.mono fun _ => List.mem_append_right _), fun e => s₃ (e ▸ q.mono fun _ => List.mem_append_right _)⟩
  have u₃ : ∀ e ∈ T₃, Under m.σ e.1 := fun e he => (p₃ e he).elim .inr (rc e)
  -- each call of the simulator
  have kT : ∀ e' ∈ T, e' ∈ trace (tab ω) ((ops P).recover m.σ m.π) ∨ Hi m.σ e'.1 ∨ Hi h₁ e'.1 ∨ Hi h₂ e'.1 ∨
      ∃ z, e'.1 = .inl z ∧ (∀ k i, z ≠ .delta k i) ∧ (∀ k δ, z ≠ .coins k δ) ∧ ∀ s', z = .salt s' → s' = s := fun e' he => by
    rw [e, ← e₂, ← e₁, ← eA] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | rfl | he | rfl | he | rfl | he | rfl
    · exact (p₃ e' he).symm.imp_right .inl
    · exact .inr (.inr (.inr (.inr ⟨_, rfl, nofun, nofun, nofun⟩)))
    · exact .inr (.inr (.inr (.inl (p₂ e' he))))
    · exact .inr (.inr (.inr (.inr ⟨_, rfl, nofun, nofun, nofun⟩)))
    · exact .inr (.inr (.inl (p₁ e' he)))
    · exact .inr (.inr (.inr (.inr ⟨_, rfl, nofun, nofun, nofun⟩)))
    · exact (pA e' he).symm.imp_right fun ⟨_, q⟩ => .inr (.inr (.inr ⟨_, q, nofun, nofun, nofun⟩))
    · exact .inr (.inr (.inr (.inr ⟨_, rfl, nofun, nofun, fun _ q => (Pt.salt.inj q).symm⟩)))
  let u' := u.add s (some m)
  have ms : u'.ms = m :: u.ms := rfl
  have free : ∀ z, Under m.σ z ∨ z = .inl (.salt s) → u'.over t (tab ω) z = tab ω z := fun z q => by
    rw [State.over, (set_none t u' z).2 fun m' hm => ?_]; · rfl
    have ne : m.σ ≠ m'.h := (List.mem_cons.1 hm).elim (fun e => e ▸ σh) fun hm => (old m' hm).1
    rcases q with q | rfl
    · exact ⟨fun q' => ne (q.hi q'), fun _ => q.ne _⟩
    · exact ⟨fun ⟨_, q⟩ => Sum.inl_ne_inr q, fun _ q => nomatch Sum.inl.inj q⟩
  have sub : ∀ e ∈ trace (tab ω) ((ops P).recover m.σ m.π), e ∈ trace (u'.over t (tab ω)) ((ops P).verify s m.π) := fun e he => by
    obtain ⟨y, hy⟩ := (trace_recover (π := m.π) (val_regrow (u'.over t (tab ω)) m.σ ..)).2
    have q := trace_verify (O := ops P) (st := s) (σ := m.σ) ((val_call _ _).trans ((free _ (.inr rfl)).trans σe.symm)) hy
    rw [(trace_congr (tab ω) _ fun e he => free _ (.inl (rc e he))).2] at q
    exact q ▸ List.mem_append_right _ (List.mem_append_left _ he)
  have fin := keep_check t (tab ω) u' s w m.π (D := T ++ D) ⟨_, .head _, rfl⟩ ?_ r hr
  · refine ⟨fin.1, congrArg (List.filterMap _) (check_b t _ _ s w _ _ r hr).2, fin.2.trans ?_⟩
    rw [List.length_append]; omega
  have up {d} (q : Seen D d) : Seen (T ++ D) d := q.mono fun _ => List.mem_append_right _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨y, hy, q⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · cases q
    · exact h.whole ⟨y, hy, q⟩
  · intro s' m' q
    rcases List.mem_cons.1 q with q | q
    · cases q; exact ms_s
    · exact h.named s' m' q
  · intro m' q
    rcases List.mem_cons.1 q with rfl | q
    · exact ⟨va, by rw [ms_s, ms_w]; exact .head _⟩
    · exact ⟨(h.valid m' q).1, .tail _ (h.valid m' q).2⟩
  · intro m' q e' he
    rcases List.mem_cons.1 q with rfl | q
    · have : e' ∈ T₃ ∨ e' = ⟨.inl (.third h₂ a' a0), m'.h⟩ ∨ e' ∈ B₂ ++ D := by
        rw [e] at he; simpa only [List.mem_append, List.mem_cons, or_assoc] using he
      rcases this with he | rfl | he
      · exact ⟨fun _ _ c => σh ((u₃ e' he).hi (hi_of_cell c)), fun _ => (u₃ e' he).ne _⟩
      · exact ⟨nofun, fun _ q => nomatch Sum.inl.inj q⟩
      · rcases (List.mem_append.1 he).elim (fun he => (outB _ he).imp_left (List.mem_append_left D)) fun he =>
          .inl (List.mem_append_right _ he) with he | q
        · exact ⟨fun _ _ c => s₃ (seen_hi he (hi_of_cell c)), fun _ q => s₃ (seen_delta he q)⟩
        · exact ⟨fun _ _ c => Under.ne (.inr (hi_of_cell c)) _ q, fun _ q' => nomatch q.symm.trans q'⟩
    · refine (List.mem_append.1 he).elim (fun he => ?_) (h.clear m' q e')
      have o := old m' q
      have k {k} (x : Under k e'.1) (ne : k ≠ m'.h) : (∀ x y, cell e' ≠ .hi m'.h x y) ∧ ∀ i, e'.1 ≠ .inl (.delta m'.h i) :=
        ⟨fun _ _ c => ne (x.hi (hi_of_cell c)), fun _ => x.ne _⟩
      rcases kT e' he with x | x | x | x | ⟨z, ez, x, -⟩
      exacts [k (rc e' x) o.1, k (.inr x) o.1, k (.inr x) o.2.1, k (.inr x) o.2.2.1,
        ⟨fun _ _ c => Under.ne (.inr (hi_of_cell c)) z ez, fun _ q => x _ _ (Sum.inl.inj (ez.symm.trans q))⟩]
  · intro m' q
    rcases List.mem_cons.1 q with rfl | q
    · exact ⟨⟨⟨.inl (.third h₂ a' a0), m'.h⟩, by rw [e]; simp, .tail _ (.head _)⟩,
        ⟨⟨.inl (.salt s), m'.σ⟩, by rw [e]; simp [inA _ salt], .head _⟩⟩
    · exact (h.seen m' q).imp up up
  · refine List.pairwise_cons.2 ⟨fun m' q => ⟨(old m' q).2.2.2, fun e => sσ (e ▸ (h.seen m' q).2),
      fun j j' k x => me ⟨m', q, .inl ⟨j, j', k, x⟩⟩, fun p p' k x => me ⟨m', q, .inr ⟨p, p', k, x⟩⟩⟩, h.beside⟩
  · intro e' he q
    refine (List.mem_append.1 he).elim (fun he => List.mem_append_left _ ?_) fun he => List.mem_append_right _ (h.asked e' he q)
    have k {k} (x : Hi k e'.1) : False := q.elim (fun ⟨_, q⟩ => x.elim fun _ x => nomatch q.symm.trans x)
      fun ⟨_, _, q⟩ => Under.ne (.inr x) _ q
    rcases kT e' he with x | x | x | x | ⟨z, ez, -, x, -⟩
    exacts [sub e' x, (k x).elim, (k x).elim, (k x).elim,
      (q.elim (fun ⟨_, q⟩ => Sum.inl_ne_inr (ez.symm.trans q)) fun ⟨_, _, q⟩ => x _ _ (Sum.inl.inj (ez.symm.trans q))).elim]
  · intro e' he s' q
    refine (List.mem_append.1 he).elim (fun he => .inr ⟨_, .head _, Eq.symm ?_⟩)
      fun he => (h.salts e' he s' q).imp_right fun ⟨y, hy, q⟩ => ⟨y, .tail _ hy, q⟩
    rcases kT e' he with x | x | x | x | ⟨z, ez, -, -, x⟩
    exacts [((rc e' x).ne _ q).elim, (Under.ne (.inr x) _ q).elim, (Under.ne (.inr x) _ q).elim, (Under.ne (.inr x) _ q).elim,
      x s' (Sum.inl.inj (ez.symm.trans q))]
  · intro s' q
    rcases List.mem_cons.1 q with rfl | q
    · exact ⟨_, .head _, rfl⟩
    · exact (h.proved s' q).imp fun y hy => ⟨.tail _ hy.1, hy.2⟩
end Vrf.Vole.Cipher
