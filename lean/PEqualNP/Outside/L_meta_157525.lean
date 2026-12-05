import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157525_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [11, 1]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157525_aux

theorem PEqualNP.Outside.L_meta_157525 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441395830105374668 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_157525_aux.witness, PEqualNP.Outside.L_meta_157525_aux.basis, by decide, ?_⟩
  decide +kernel
