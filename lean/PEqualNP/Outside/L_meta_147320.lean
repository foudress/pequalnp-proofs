import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147320_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.or, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147320_aux

theorem PEqualNP.Outside.L_meta_147320 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578661999786849267 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_147320_aux.witness, PEqualNP.Outside.L_meta_147320_aux.basis, by decide, ?_⟩
  decide +kernel
