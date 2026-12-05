import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147260_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147260_aux

theorem PEqualNP.Outside.L_meta_147260 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723315853970496989 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_147260_aux.witness, PEqualNP.Outside.L_meta_147260_aux.basis, by decide, ?_⟩
  decide +kernel
