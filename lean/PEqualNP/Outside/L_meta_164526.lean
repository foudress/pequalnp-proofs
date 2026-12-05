import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164526_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [10, 3]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164526_aux

theorem PEqualNP.Outside.L_meta_164526 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158790775293358080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_164526_aux.witness, PEqualNP.Outside.L_meta_164526_aux.basis, by decide, ?_⟩
  decide +kernel
