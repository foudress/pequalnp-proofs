import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147189_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147189_aux

theorem PEqualNP.Outside.L_meta_147189 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1077936128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147189_aux.witness, PEqualNP.Outside.L_meta_147189_aux.basis, by decide, ?_⟩
  decide +kernel
