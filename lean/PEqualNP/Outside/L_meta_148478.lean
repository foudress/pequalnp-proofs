import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148478_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148478_aux

theorem PEqualNP.Outside.L_meta_148478 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403899422976168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_148478_aux.witness, PEqualNP.Outside.L_meta_148478_aux.basis, by decide, ?_⟩
  decide +kernel
