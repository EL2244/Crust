import Vrf.Ring.Proof.HonestBirthday
import Vrf.Ring.Proof.HonestRuns
/-! # The forger beside the shadows: what its claim means at the end of the run -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
theorem calls_up {A B α : Type} {R : A → Type} {R' : B → Type} (p : Prog A R α) : (up (R' := R') p).Calls second 0 :=
  Prog.Calls.via (o' := second) (k := 0) (g := fun z => call (R := Two R R') (.inl z)) (fun _ => Prog.Calls.call_zero rfl _) (Prog.Calls.none p 0)
theorem query_simulated {S W Z P K : Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V P K) (ν) (b : Bool) (z : Z)
    (u : At Γ) : ∀ r ∈ (under (ro ν) (Γ.query b) z u).support, r.2.1.simulated = u.1.simulated := by
  intro r hr
  simp only [under, System.query] at hr
  split at hr <;> simp only [lawWith_pure, lawWith_map, PMF.pure_map, PMF.map_comp, PMF.mem_support_map_iff,
    PMF.mem_support_pure_iff] at hr
  · subst hr; cases b <;> rfl
  · obtain ⟨y, -, rfl⟩ := hr; cases b <;> rfl
theorem ro_holds {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {z T r} (h : r ∈ (ro ν z T).support) :
    r.2 z = some r.1 ∧ ∀ z', z' ≠ z → r.2 z' = T z' := by
  rw [(mem_ro _ h).1]; exact ⟨update_self .., fun _ n => update_of_ne n ..⟩
namespace Scheme
variable {W : Ideal.World} {K X M V Y α : Type} (S : Scheme W K X M V) {U : ℕ} (ω : W.Ω) (b : Bool)
  (f : Fin U × Option X → V) (pk : Fin U → V)
theorem shade_up (c : Calc W α) (u : S.At) : lawWith (S.shade ω b f pk) (S.base (up c.prog)) u = .pure (c.val ω, u) := by
  rw [base, up, via_via]
  exact lawWith_calc (h := S.shade ω b f pk) (fun z u => by simp only [via_call, lawWith_call, shade_world]) c u
theorem shade_own (p : Prog S.Z S.RZ α) (u : S.At) :
    lawWith (S.shade ω b f pk) (S.base (own p)) u = lawWith (under (ro S.ν) (S.Γ.query b)) p u := by
  rw [base, own, via_via, lawWith_via]; congr 1; funext z u; simp only [via_call, lawWith_call, shade_hash]
theorem shade_verify (s : S.St) (π : S.Pf) (u : S.At) : lawWith (S.shade ω b f pk) (S.base (S.verify s π)) u =
    lawWith (under (ro S.ν) (S.Γ.query b)) (S.Γ.verify (s, (S.inst s).val ω) π) u := by
  rw [verify, base, via_bind, lawWith_seq]
  exact (congrArg (PMF.bind · _) (S.shade_up ω b f pk _ u)).trans ((PMF.pure_bind ..).trans (S.shade_own ..))

variable [Fintype Y] [Nonempty Y]
/-- The shadows beside the outer hash. -/
abbrev outer := under (S.shade ω b f pk) (keeps fun _ : X × V => unif Y)
/-- Every simulated statement is on the list of served requests. -/
theorem noting_inv (p : S.Forges U Y α) : ∀ r ∈ (lawWith (S.outer ω b f pk) (p.serve S.noting []) (fun _ => none, first₀ S.Γ)).support,
    ∀ y ∈ r.2.2.1.simulated, y.1 ∈ r.1.2 := by
  refine lawWith_serve_inv (Inv := fun (l : List S.St) (u : Tab (fun _ : X × V => Y) × S.At) => ∀ y ∈ u.2.1.simulated, y.1 ∈ l) (fun c l u i r hr => ?_) p (by simp [first₀])
  rcases c with (z | z | ⟨j, x⟩ | ⟨j, root, p, x, m⟩) | a <;>
    simp only [noting, lawWith_map, lawWith_call, keeps_inl, keeps_inr, PMF.map_comp, shade_world, shade_value, shade_hash,
      shade_prove, PMF.pure_map, PMF.mem_support_pure_iff] at hr
  · subst hr; exact i
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    intro x hx; exact i x (query_simulated S.Γ S.ν b z u.2 y hy ▸ hx)
  · subst hr; exact i
  · split at hr
    · simp only [host, sim_simulate, PMF.map_comp] at hr
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (i x hx)
    · simp only [PMF.pure_map, PMF.mem_support_pure_iff] at hr; subst hr; exact i
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact i

/-- The program inside `claimed`. -/
def claimBody (A : S.Forger U Y) (pk : Fin U → V) : S.Forges U Y (S.Forgery U × S.St × S.Pf × Prop) := do
  let r ← (A pk).serve S.noting []
  match r.1 with
  | .ring g x m v π =>
    let root ← up (S.base (up (S.T.root g).prog))
    pure (r.1, ⟨root, x, m, v⟩, π, ⟨root, x, m, v⟩ ∉ r.2 ∧ ∀ a ∈ S.T.keys g, ∃ i, a = pk i)
  | .frame s π i x' =>
    let v' : V ← up (call (R := Ask.Reply S) (.value i x'))
    let y : Y ← call (R := Two (Ask.Reply S) fun _ => Y) (.inr (s.x, s.v))
    let y' : Y ← call (R := Two (Ask.Reply S) fun _ => Y) (.inr (x', v'))
    pure (r.1, s, π, s ∉ r.2 ∧ y = y')
theorem claimed_eq (A : S.Forger U Y) : S.claimed A pk = aside (fun _ => unif Y) (S.claimBody A pk) := rfl
omit [Fintype Y] [Nonempty Y] in
theorem calls_noting {p : S.Forges U Y α} {q : ℕ} (c : p.Calls second q) (l) : (p.serve S.noting l).Calls second q := by
  have := Prog.Calls.serve (o' := second) (k := 1) (h := S.noting) (fun c l => ?_) c l
  · simpa using this
  rcases c with (z | z | ⟨j, x⟩ | ⟨j, root, p, x, m⟩) | a <;> exact (Prog.Calls.call _).map.mono (by simp)
omit [Fintype Y] [Nonempty Y] in
theorem calls_claimBody {A : S.Forger U Y} {q : ℕ} (c : (A pk).Calls second q) : (S.claimBody A pk).Calls second (q + 2) := by
  refine (S.calls_noting c _).bind fun r => ?_
  split
  · exact (calls_up _).bind_le (fun _ => .pure _ 0) (by omega)
  · exact (calls_up _).bind_le (fun _ => (Prog.Calls.call_one _).bind fun _ => (Prog.Calls.call_one _).bind fun _ => .pure _ 0) le_rfl
/-- What a true claim says, when no two points of the outer hash share a value. -/
def Means : S.Forgery U → S.St → Prop
  | .ring g .., s => s.root = (S.T.root g).val ω ∧ ∀ a ∈ S.T.keys g, ∃ i, a = pk i
  | .frame s' _ i x', s => s = s' ∧ s.x = x' ∧ s.v = f (i, some x')
theorem claim_means (A : S.Forger U Y) :
    ∀ r ∈ (lawWith (S.outer ω b f pk) (S.claimBody A pk) (fun _ => none, first₀ S.Γ)).support, r.1.2.2.2 →
      (∀ c, (r.1.2.1, c) ∉ r.2.2.1.simulated) ∧ (S.Means ω f pk r.1.1 r.1.2.1 ∨ Clash r.2.1) := by
  intro r hr w
  obtain ⟨⟨⟨a, l⟩, T, u⟩, hy, hr⟩ := mem_lawWith_seq.1 hr
  have i := S.noting_inv ω b f pk _ _ hy
  rcases a with ⟨g, x, m, v, π⟩ | ⟨s, π, j, x'⟩
  · simp only [lawWith_seq, keeps_up, shade_up, PMF.pure_map, PMF.pure_bind, lawWith_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    exact ⟨fun c hc => w.1 (i _ hc), .inl ⟨rfl, w.2⟩⟩
  · simp only [lawWith_seq, keeps_up, lawWith_call, shade_value, PMF.pure_map, PMF.pure_bind, lawWith_pure, keeps_inr,
      PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr
    obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨y', hy', rfl⟩, rfl⟩ := hr
    refine ⟨fun c hc => w.1 (i _ hc), ?_⟩
    by_cases e : (s.x, s.v) = (x', f (j, some x'))
    · exact .inl ⟨rfl, congrArg Prod.fst e, congrArg Prod.snd e⟩
    · refine .inr ⟨_, _, y.1, e, ?_, ?_⟩
      · exact ((ro_holds hy').2 _ e).trans (ro_holds hy).1
      · exact (ro_holds hy').1.trans (congrArg some w.2.symm)
theorem shade_claimed (A : S.Forger U Y) (φ) : mean (lawWith (S.shade ω b f pk) (S.claimed A pk) (first₀ S.Γ)) φ =
    mean (lawWith (S.outer ω b f pk) (S.claimBody A pk) (fun _ => none, first₀ S.Γ)) fun r => φ (r.1, r.2.2) := by
  rw [claimed_eq, aside, mean_lawWith_map, mean_lawWith_serve]
end Scheme
end Vrf.Ring
