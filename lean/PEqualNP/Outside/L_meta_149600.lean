import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149600_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149600_aux

theorem PEqualNP.Outside.L_meta_149600 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746845352968290303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149600_aux.witness, PEqualNP.Outside.L_meta_149600_aux.basis, by decide, ?_⟩
  decide +kernel
