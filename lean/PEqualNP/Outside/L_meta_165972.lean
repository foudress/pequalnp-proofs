import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165972_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [9, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165972_aux

theorem PEqualNP.Outside.L_meta_165972 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085040967377809648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_165972_aux.witness, PEqualNP.Outside.L_meta_165972_aux.basis, by decide, ?_⟩
  decide +kernel
