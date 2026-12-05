import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170129_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170129_aux

theorem PEqualNP.Outside.L_meta_170129 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1248923528725921791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170129_aux.witness, PEqualNP.Outside.L_meta_170129_aux.basis, by decide, ?_⟩
  decide +kernel
