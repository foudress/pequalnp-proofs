import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150685_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [6, 6]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150685_aux

theorem PEqualNP.Outside.L_meta_150685 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689345503322125107 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150685_aux.witness, PEqualNP.Outside.L_meta_150685_aux.basis, by decide, ?_⟩
  decide +kernel
