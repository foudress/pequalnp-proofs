import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165931_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.and, [12, 10]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165931_aux

theorem PEqualNP.Outside.L_meta_165931 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374963558883559424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_165931_aux.witness, PEqualNP.Outside.L_meta_165931_aux.basis, by decide, ?_⟩
  decide +kernel
