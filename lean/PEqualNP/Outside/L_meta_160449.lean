import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160449_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160449_aux

theorem PEqualNP.Outside.L_meta_160449 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427321935239774122 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_160449_aux.witness, PEqualNP.Outside.L_meta_160449_aux.basis, by decide, ?_⟩
  decide +kernel
