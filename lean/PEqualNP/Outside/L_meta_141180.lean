import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141180_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [8, 5]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141180_aux

theorem PEqualNP.Outside.L_meta_141180 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687723738628096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141180_aux.witness, PEqualNP.Outside.L_meta_141180_aux.basis, by decide, ?_⟩
  decide +kernel
