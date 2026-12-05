import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158364_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158364_aux

theorem PEqualNP.Outside.L_meta_158364 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (994732563632095231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158364_aux.witness, PEqualNP.Outside.L_meta_158364_aux.basis, by decide, ?_⟩
  decide +kernel
