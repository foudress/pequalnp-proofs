import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159671_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159671_aux

theorem PEqualNP.Outside.L_meta_159671 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6147488534460646464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159671_aux.witness, PEqualNP.Outside.L_meta_159671_aux.basis, by decide, ?_⟩
  decide +kernel
