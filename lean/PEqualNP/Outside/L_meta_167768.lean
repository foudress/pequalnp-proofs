import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167768_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167768_aux

theorem PEqualNP.Outside.L_meta_167768 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920372307062935439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_167768_aux.witness, PEqualNP.Outside.L_meta_167768_aux.basis, by decide, ?_⟩
  decide +kernel
