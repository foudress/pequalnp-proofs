import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145780_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145780_aux

theorem PEqualNP.Outside.L_meta_145780 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978408675840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145780_aux.witness, PEqualNP.Outside.L_meta_145780_aux.basis, by decide, ?_⟩
  decide +kernel
