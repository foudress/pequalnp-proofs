import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152127_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152127_aux

theorem PEqualNP.Outside.L_meta_152127 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382464077824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_152127_aux.witness, PEqualNP.Outside.L_meta_152127_aux.basis, by decide, ?_⟩
  decide +kernel
