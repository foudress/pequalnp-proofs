import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145751_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.or, [10, 6]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145751_aux

theorem PEqualNP.Outside.L_meta_145751 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422724146978531840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_145751_aux.witness, PEqualNP.Outside.L_meta_145751_aux.basis, by decide, ?_⟩
  decide +kernel
