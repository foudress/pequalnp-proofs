import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141633_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 3]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141633_aux

theorem PEqualNP.Outside.L_meta_141633 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967890214453232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_141633_aux.witness, PEqualNP.Outside.L_meta_141633_aux.basis, by decide, ?_⟩
  decide +kernel
