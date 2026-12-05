import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151592_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151592_aux

theorem PEqualNP.Outside.L_meta_151592 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17650997754299940864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151592_aux.witness, PEqualNP.Outside.L_meta_151592_aux.basis, by decide, ?_⟩
  decide +kernel
