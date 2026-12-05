import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168132_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168132_aux

theorem PEqualNP.Outside.L_meta_168132 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529408558504390655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_168132_aux.witness, PEqualNP.Outside.L_meta_168132_aux.basis, by decide, ?_⟩
  decide +kernel
