import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155929_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [10, 0]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155929_aux

theorem PEqualNP.Outside.L_meta_155929 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382473034368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_155929_aux.witness, PEqualNP.Outside.L_meta_155929_aux.basis, by decide, ?_⟩
  decide +kernel
