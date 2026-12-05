import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159308_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159308_aux

theorem PEqualNP.Outside.L_meta_159308 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967951785066495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159308_aux.witness, PEqualNP.Outside.L_meta_159308_aux.basis, by decide, ?_⟩
  decide +kernel
