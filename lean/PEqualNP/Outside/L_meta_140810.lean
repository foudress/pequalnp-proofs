import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140810_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [4, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140810_aux

theorem PEqualNP.Outside.L_meta_140810 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446669306918862847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_140810_aux.witness, PEqualNP.Outside.L_meta_140810_aux.basis, by decide, ?_⟩
  decide +kernel
