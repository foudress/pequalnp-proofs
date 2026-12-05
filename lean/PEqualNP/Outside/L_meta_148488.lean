import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148488_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148488_aux

theorem PEqualNP.Outside.L_meta_148488 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4279173135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148488_aux.witness, PEqualNP.Outside.L_meta_148488_aux.basis, by decide, ?_⟩
  decide +kernel
