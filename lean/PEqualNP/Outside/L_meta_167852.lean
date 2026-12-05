import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167852_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [11, 0]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167852_aux

theorem PEqualNP.Outside.L_meta_167852 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072362110890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_167852_aux.witness, PEqualNP.Outside.L_meta_167852_aux.basis, by decide, ?_⟩
  decide +kernel
