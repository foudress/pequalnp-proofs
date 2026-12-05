import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165948_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165948_aux

theorem PEqualNP.Outside.L_meta_165948 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (274442290138648335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_165948_aux.witness, PEqualNP.Outside.L_meta_165948_aux.basis, by decide, ?_⟩
  decide +kernel
