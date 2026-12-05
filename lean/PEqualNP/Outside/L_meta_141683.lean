import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141683_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141683_aux

theorem PEqualNP.Outside.L_meta_141683 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4785151913492479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141683_aux.witness, PEqualNP.Outside.L_meta_141683_aux.basis, by decide, ?_⟩
  decide +kernel
