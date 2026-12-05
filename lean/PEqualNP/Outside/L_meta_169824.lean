import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169824_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [11, 6]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169824_aux

theorem PEqualNP.Outside.L_meta_169824 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740367152774304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169824_aux.witness, PEqualNP.Outside.L_meta_169824_aux.basis, by decide, ?_⟩
  decide +kernel
