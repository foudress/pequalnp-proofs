import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158636_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [12, 8]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158636_aux

theorem PEqualNP.Outside.L_meta_158636 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14758239903800098815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158636_aux.witness, PEqualNP.Outside.L_meta_158636_aux.basis, by decide, ?_⟩
  decide +kernel
