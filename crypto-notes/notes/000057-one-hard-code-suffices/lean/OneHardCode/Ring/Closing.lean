import OneHardCode.Ring.Chain
import OneHardCode.Ring.Cipher

/-!
# Closing the ring

Encrypt the secrets of the first node's pads under a short key, and let the program of the chain decrypt them and output the first
mask. On that key, the end of the chain cancels its beginning. Nobody who lacks the key can tell, because the ciphertext might as
well be a dummy, and then the chain is open. The program also outputs a uniform *target*, so that the ring adds up to the target
and not to zero.
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Cryptography Fintype

variable {P K D V : Type} [AddCommGroup P] [Fintype D] [AddCommGroup V] [Module F2 V] {noise : Set V}
  {g s n n' u u' a c size cost : ℕ} {ε : ℝ}

namespace Chain
variable (R : Segments K g s) (d₀ : D)

/-- What the program of the ring computes from the ciphertext and the key: the first stack, and a one that selects the target. -/
def rebuild (decrypt : P × (K → F2) → D → F2) (x : (Fin g × Str s × D → P) × (K → F2)) : Option D → F2 :=
  codeword (fun d => unit (some d)) (stack (fun k d => decrypt (x.1 (k, R.read k x.2, d), x.2)) d₀) + unit none

/-- The program is cheap, because it decrypts only those columns that the stack uses. -/
theorem program_rebuild {decrypt : P × (K → F2) → D → F2} (program : Program decrypt (2 ^ a) (2 ^ c))
    (sparse : ∀ x, Sparse u (decrypt x)) (pos : 0 < u) (hD : card D ≤ 2 ^ a) (hs : s ≤ a) (hg : g ≤ 2 ^ c) (hs' : s ≤ 2 ^ c)
    (hu : u ≤ 2 ^ c) (le : c ≤ a) : Program (rebuild R d₀ decrypt) (2 ^ (5 * a + 40)) (2 ^ (2 * (g * c) + 3 * c + 40)) := by
  have column (k d) := Program.select (address := fun x : (Fin g × Str s × D → P) × (K → F2) => R.read k x.2)
    (fun j => .read (.key (R.place k j))) fun v => program.read_part fun text : Fin g × Str s × D → P => text (k, v, d)
  have first := Program.stack (P := Fin g × Str s × D → P) (Φ := fun x k d => decrypt (x.1 (k, R.read k x.2, d), x.2)) pos
    (fun _ _ _ => sparse _) column d₀
  have both := (first.continue_sparse (fun _ => sparse_stack fun _ _ => sparse _) fun d => .output (some d)).add (.output none)
  exact both.mono (by count_bits) (by count_bits)

/-- What the outputs of that program select from: the table of the first node, and the target. -/
def ends (target : V) (Λ : D → Bool × D → V) (o : Option D) : V := o.elim target fun d => ∑ e, Λ d (e, d₀)

/-- **The list of the ring** has all members of all links. It is published with the target. -/
def published {F : P × (K → F2) → Option D → F2} (G : Graph F size cost) (target : V) (Λ : D → Bool × D → V)
    (pads : G.Node × Fin g × Str s × D → (D → F2) × (Bool × D → V)) (text : P) :
    ((G.Node × Fin g × Str s × D) × Bool × D → V) × V :=
  (fun i => link G R d₀ Λ pads (ends d₀ target Λ) text i.1 i.2, target)

/-- **The ring closes** if some key decrypts the text to the secrets of the first node. -/
theorem closes {decrypt : P × (K → F2) → D → F2} (G : Graph (rebuild R d₀ decrypt) size cost) (pos : 0 < u) (target : V)
    (Λ : D → Bool × D → V) {pads : G.Node × Fin g × Str s × D → (D → F2) × (Bool × D → V)}
    (short : ∀ i, Sparse u (pads i).1 ∧ ∀ q, SumOf noise u ((pads i).2 q)) {text : Fin g × Str s × D → P} {key : K → F2}
    (opens : ∀ n, decrypt (text n, key) = (pads (G.start, n)).1) :
    SumOf (Set.range (published R d₀ G target Λ pads text).1 ∪ noise) (cost * (2 * (g * (u ^ g * (1 + u))))) target := by
  refine (sum_of_links G R d₀ Λ pads (ends d₀ target Λ) pos
    (fun i => ⟨(short i).1, fun q => ((short i).2 q).map id (fun _ _ => rfl) fun _ => Or.inr⟩) text
    (fun i q => Or.inl ⟨(i, q), rfl⟩) key).congr ?_
  simp only [rebuild, opens, codeword_add, codeword_codeword, codeword_unit]
  exact add_add_cancel_left _ _

/-- **The open chain looks uniform.** That is the case if the text has nothing to do with the pads. -/
theorem open_looks_uniform [Finite V] {F : P × (K → F2) → Option D → F2} (G : Graph F size cost)
    {list : Law (D → Bool × D → V)} {pad : Law ((D → F2) × (Bool × D → V))}
    (hidden : Pseudorandom ε (list.prod pad) (fun x => x.1) fun x => codeword x.1 x.2.1 + x.2.2) (dummy : Law P) :
    ((unif V).bind fun target => (list.prod (pad.iid _)).bind fun x => dummy.map (published R d₀ G target x.1 x.2))
      ∼[card (G.Node × Fin g × Str s × D) * ε] unif _ := by
  have linear (target : V) (o) : Affine fun Λ => ends d₀ target Λ o := by cases o <;> simp only [ends, Option.elim] <;> affine
  have chain := Near.bind (unif V) fun target _ => Near.bind dummy fun text _ =>
    (pseudorandom G R d₀ hidden (ends d₀ target) (linear target) text).near_unif.map
      fun links => (fun i : (G.Node × Fin g × Str s × D) × Bool × D => links i.1 i.2, target)
  refine chain.congr (by reorder) ?_
  simp only [Law.bind_const]
  exact (law_prod' fun x : (G.Node × Fin g × Str s × D → Bool × D → V) × V => (fun i : _ × _ => x.1 i.1 i.2, x.2)).symm.trans
    (law_onto fun y => ⟨(fun i q => y.1 (i, q), y.2), rfl⟩)

end Chain

variable [Finite V]

/-- What the ring starts from. There is a public list, indexed by `D`, of families with the members `M`. The sum of `u` entries and
of noise, drawn independently of the list, looks uniform. The list itself need not. -/
def PadsOnOneList (noise : Set V) (D M : Type) [Fintype D] [Finite M] (u : ℕ) (ε : ℝ) : Prop :=
  ∃ (list : Law (D → M → V)) (pad : Law ((D → F2) × (M → V))),
    Pseudorandom ε (list.prod pad) (fun x => x.1) (fun x => codeword x.1 x.2.1 + x.2.2) ∧
    ∀ F ∈ pad.support, Sparse u F.1 ∧ ∀ q, SumOf noise u (F.2 q)

/-- A list of at most `n` entries and a target look uniform, though the target is a sum of at most `u` entries and noise terms. -/
def HiddenRelation (noise : Set V) (n u : ℕ) (ε : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (μ : Law ((ι → V) × V)),
    card ι ≤ n ∧ μ ∼[ε] unif _ ∧ ∀ x ∈ μ.support, SumOf (Set.range x.1 ∪ noise) u x.2

omit [Module F2 V] in
theorem HiddenRelation.mono (h : HiddenRelation noise n u ε) (hn : n ≤ n') (hu : u ≤ u') : HiddenRelation noise n' u' ε :=
  let ⟨ι, fintype, μ, entries, near, relation⟩ := h
  ⟨ι, fintype, μ, entries.trans hn, near, fun x hx => (relation x hx).mono hu⟩

/-- **The ring** (Lemma 15.13). The number `g` of segments multiplies the exponent of the length, so the key has to be short. -/
theorem PadsOnOneList.ring [Nonempty D] (pads : PadsOnOneList noise D (Bool × D) u ε) (R : Segments K g s)
    (cipher : SparseCipher (Fin g × Str s × D) D K u a c ε) (pos : 0 < u) (hD : card D ≤ 2 ^ a) (hs : s ≤ a)
    (hg : g ≤ 2 ^ c) (hs' : s ≤ 2 ^ c) (hu : u ≤ 2 ^ c) (large : 100 ≤ c) (le : c ≤ a) :
    HiddenRelation noise (2 ^ (10 * a)) (2 ^ (3 * (g * c) + 6 * c)) (2 ^ (10 * a) * ε) := by
  obtain ⟨list, pad, hidden, short⟩ := pads
  obtain ⟨P, _, decrypt, program, sparse, dummy, encrypts⟩ := cipher
  choose encrypt secure correct using encrypts
  obtain ⟨d₀⟩ := ‹Nonempty D›
  obtain ⟨G⟩ := (Chain.program_rebuild R d₀ program sparse pos hD hs hg hs' hu le).graph
  have nonneg := hidden.nonneg
  have nodes := G.card_le
  have strings : card (Str s) = 2 ^ s := by simp
  -- Draw the target, the public list and all pads, and encrypt the secrets of the first node.
  refine ⟨_, inferInstance, (unif V).bind fun target => (list.prod (pad.iid (G.Node × Fin g × Str s × D))).bind fun x =>
    (encrypt fun n => (x.2 (G.start, n)).1).map (Chain.published R d₀ G target x.1 x.2), ?entries, ?uniform, ?relation⟩
  case entries => simp only [card_prod, card_fin, card_bool, strings]; count_bits
  case uniform =>
    -- The list is an affine function of the text, so a dummy text goes unnoticed.
    have cut_open := Near.bind (unif V) fun target _ => Near.bind (list.prod (pad.iid (G.Node × Fin g × Str s × D))) fun x _ =>
      (secure fun n => (x.2 (G.start, n)).1).map (Chain.published R d₀ G target x.1 x.2)
        (.pair (.pi fun i => Chain.link_affine ..) (.const _))
    refine (cut_open.trans (Chain.open_looks_uniform R d₀ G hidden dummy)).mono ?_
    simp only [card_prod, card_fin, strings]; count_bits
  case relation =>
    simp only [Law.mem_support_bind (μ := unif V), Law.mem_support_bind (μ := list.prod _), Law.mem_support_map]
    rintro _ ⟨target, -, ⟨Λ, pads⟩, drawn, text, encrypted, rfl⟩
    have short (i) := short _ (Law.mem_support_pi.1 (Law.mem_support_prod.1 drawn).2 i)
    obtain ⟨key, opens⟩ := correct _ text encrypted
    exact (Chain.closes R d₀ G pos target Λ short fun n => opens n (short _).1).mono (by count_bits)

end OneHardCode.Planting
