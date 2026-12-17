
type ('a, 'b) iffT = ('a -> 'b) * ('b -> 'a)

type ('a, 'r) rocq_Reflexive = 'a -> 'r

type ('a, 'r) rocq_Transitive = 'a -> 'a -> 'a -> 'r -> 'r -> 'r

type ('a, 'r, 'x) subrelation = 'a -> 'a -> 'r -> 'x
