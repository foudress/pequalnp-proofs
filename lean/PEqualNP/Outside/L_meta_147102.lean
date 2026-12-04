import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147102_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [10, 6]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147102_aux

theorem PEqualNP.Outside.L_meta_147102 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250072459981683440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_147102_aux.witness, PEqualNP.Outside.L_meta_147102_aux.basis, by decide, ?_⟩
  decide +kernel
