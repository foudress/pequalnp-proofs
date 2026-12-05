import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144207_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [8, 0]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144207_aux

theorem PEqualNP.Outside.L_meta_144207 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369900232255139566 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144207_aux.witness, PEqualNP.Outside.L_meta_144207_aux.basis, by decide, ?_⟩
  decide +kernel
