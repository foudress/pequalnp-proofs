import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158680_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158680_aux

theorem PEqualNP.Outside.L_meta_158680 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13546603375335781375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158680_aux.witness, PEqualNP.Outside.L_meta_158680_aux.basis, by decide, ?_⟩
  decide +kernel
