import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140953_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140953_aux

theorem PEqualNP.Outside.L_meta_140953 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363048877513896437 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140953_aux.witness, PEqualNP.Outside.L_meta_140953_aux.basis, by decide, ?_⟩
  decide +kernel
