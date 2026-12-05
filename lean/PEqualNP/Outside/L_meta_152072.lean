import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152072_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152072_aux

theorem PEqualNP.Outside.L_meta_152072 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374386239730089984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_152072_aux.witness, PEqualNP.Outside.L_meta_152072_aux.basis, by decide, ?_⟩
  decide +kernel
