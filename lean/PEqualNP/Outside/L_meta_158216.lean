import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158216_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158216_aux

theorem PEqualNP.Outside.L_meta_158216 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13901135133935321280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158216_aux.witness, PEqualNP.Outside.L_meta_158216_aux.basis, by decide, ?_⟩
  decide +kernel
